import VersoManual
import VersoBlueprint.PreviewManifest
import superperm6.Blueprint

open Verso Doc
open Verso.Genre Manual

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc superperm6.Blueprint)
    args
    (extensionImpls := by exact extension_impls%)
