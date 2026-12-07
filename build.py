#!/usr/bin/env python3
# 把 engine.js + app.js 内联进 shell.html，生成单文件 index.html
import pathlib

base = pathlib.Path(__file__).parent
shell = (base / "shell.html").read_text(encoding="utf-8")
engine = (base / "engine.js").read_text(encoding="utf-8")
app = (base / "app.js").read_text(encoding="utf-8")

out = shell.replace("/*__ENGINE__*/", engine).replace("/*__APP__*/", app)
(base / "index.html").write_text(out, encoding="utf-8")
print("built index.html", len(out), "bytes")
