import Model

open Glass

def report (label : String) (s h b k : Nat) (lost : Bool) : IO Unit := do
  let ops := route h b k lost
  let bound := match need ops with
    | none => "impossible for every stock"
    | some n => s!"least initial stock = {n}"
  IO.println s!"{label}: {bound}"
  IO.println s!"  stock={s} cap={h} gain={b} demand={k} lost={lost} feasible={greedy s ops}"

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    report "W8, lost after five minutes" 1000000 0 0 1 true
    report "Exit found" 2 0 0 1 false
    report "Allow empty application" 2 0 0 0 true
    report "Hypothetical exception" 2 1 0 1 true
    report "Hypothetical delivery" 2 0 1 1 true
    report "Larger residual requirement" 3 2 1 3 true
  else
    match args.map String.toNat? with
    | [some s, some h, some b, some k] =>
      report "Custom five-minute fallback" s h b k true
      IO.println s!"  robust for stock>=2, gain>={b}, demand<={k}: {decide (k ≤ min 2 h + b)}"
    | _ => throw <| IO.userError "Usage: lake exe audit [STOCK CAP GAIN DEMAND]"
