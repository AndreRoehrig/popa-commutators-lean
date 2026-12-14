module

public import C85.Popa

/- The statements below use Mathlib objects directly, without local definitions. -/
@[expose] public section
open Filter Topology
universe u

/-- The exact error in Popa's question, with composition and the identity map explicit. -/
theorem C85.popa_exponent (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : ¬ Module.Finite ℂ H) :
    Tendsto (fun ε : ℝ =>
      Real.log (sInf {r : ℝ | ∃ S T : H →L[ℂ] H,
        ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε ∧ r = ‖S‖ * ‖T‖}) /
        Real.log (Real.log (1 / ε))) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
  C85.exact_error_limit hH

/-- The catalogue uses an error tolerance. Here the ordinary limit exists as well. -/
theorem C85.catalogue_limit (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : ¬ Module.Finite ℂ H) :
    Tendsto (fun ε : ℝ =>
      Real.log (sInf {r : ℝ | ∃ D X : H →L[ℂ] H,
        ‖D.comp X - X.comp D - ContinuousLinearMap.id ℂ H‖ ≤ ε ∧ r = ‖D‖ * ‖X‖}) /
        Real.log (Real.log (1 / ε))) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
  C85.exponent_limit hH

theorem C85.catalogue_equality (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : ¬ Module.Finite ℂ H) :
    limsup (fun ε : ℝ =>
      Real.log (sInf {r : ℝ | ∃ D X : H →L[ℂ] H,
        ‖D * X - X * D - 1‖ ≤ ε ∧ r = ‖D‖ * ‖X‖}) /
        Real.log (Real.log (1 / ε))) (𝓝[>] 0) = 1 :=
  (C85.catalogue_limit H hH).limsup_eq
