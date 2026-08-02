import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import superperm6.Chapters.Statement
import superperm6.Chapters.Path
import superperm6.Chapters.UpperBound
import superperm6.Chapters.LowerBound
import superperm6.Chapters.Review

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The exact length of a shortest superpermutation on six symbols" =>

This Blueprint exposes the mathematical interface and the formal dependency
chain ending in `Superperm6.main_theorem`.  It distinguishes structural Lean
proofs from finite computations discharged by `native_decide`, and records the
scope of the independent formalization review.

{include 0 superperm6.Chapters.Statement}
{include 0 superperm6.Chapters.Path}
{include 0 superperm6.Chapters.UpperBound}
{include 0 superperm6.Chapters.LowerBound}
{include 0 superperm6.Chapters.Review}

{blueprint_graph}
{blueprint_summary}
