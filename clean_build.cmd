@echo off
setlocal
cd /d "%~dp0"

call lake clean && call lake build --wfail --no-ansi
set "code=%errorlevel%"

rem Explorer starts scripts with "cmd /c", a normal cmd window does not
set "cl=%cmdcmdline:"=%"
if not "%cl%"=="%cl:/c=%" (
    echo.
    pause
)

exit /b %code%
