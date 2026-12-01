;;;; test/cli-test.lisp — bin/sqlp's arguments, in the image.
;;;;
;;;; Calls SQLITE-PURE.SHELL:MAIN the way bin/sqlp does, minus the process.  The shell
;;;; writes to file descriptors 1 and 2 itself (as shell.c does), so only -h/--help,
;;;; which prints on *standard-output*, is captured; the rest is checked by exit code.

(in-package #:sqlite-pure.test)

(defun call-sqlp (&rest args)
  "MAIN on ARGS => (values exit-code stdout)."
  (let* ((code nil)
         (out (with-output-to-string (*standard-output*)
                (setf code (sqlite-pure.shell:main (cons "sqlp" args))))))
    (values code out)))

(defun run-cli ()
  (let ((fails 0))
    (flet ((check (name ok) (format t "  ~:[FAIL~;ok  ~]  ~a~%" ok name) (unless ok (incf fails))))
      (format t "~&=== sqlp command ===~%")
      (dolist (flag '("--help" "-h"))
        (multiple-value-bind (code out) (call-sqlp flag)
          (check (format nil "~a: usage on stdout, exit 0" flag)
                 (and (eql code 0) (search "usage: sqlp" out)))))
      ;; sqlite3's answer to an unknown option, which sqlp matches: stderr, exit 1
      (check "an unknown option: exit 1, as sqlite3" (eql 1 (call-sqlp "-nosuchopt")))
      (check "a missing option argument: exit 1, as sqlite3" (eql 1 (call-sqlp "-separator"))))
    (format t "sqlp command: ~d failed~%" fails)
    (zerop fails)))
