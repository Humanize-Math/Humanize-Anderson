import PaperAlignment.CommonPhiConeMask

noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiConeBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}

open private reflected from Critical.MaskHeatMoment
private abbrev μ : Measure UnitTorus := volume

variable {ψ : C(UnitTorus,ℝ)} {k w : ℝ}


variable {Z : Type} [MeasurableSpace Z] {β τ N : ℝ} {s : Setup β}
  (f : Rule Z) (r : Mesh s N τ) (hG : matrixCube G (1/8)) (hn : 0 < n)
  (d : Sample Z) (z : Z)
theorem coneFee_pos : 0 < coneFee := by unfold coneFee; positivity

theorem prepared (j : ℕ) (hj : j < r.k) (m : Method s)
    (fit : Fits s N n m.width.B) (hw : r.t (j+1) = w^2) (hw' : 0 < w)
    (hv : ∀ (χ : C(UnitTorus, ℂ)) u, d.V z (torusMultiplication χ u) =
      torusMultiplication χ (d.V z u)) :
    Decay.Prepared ((stage f r hG hn d j).V z) w coneFee := by
  have hh (i : ℕ) (hi : i ≤ j) :
      Decay.Prepared ((stage f r hG hn d i).V z) w ((i:ℝ)*(coneFee*(64*s.M/n^2))) := by
    induction i with
    | zero =>
      rw [stage,Nat.cast_zero,zero_mul]
      exact Decay.Prepared.locality (fun ψ => hv (unitTorusExponentialWeight ψ))
    | succ i ih =>
      let l := stage f r hG hn d i
      have ht : Real.sqrt (r.t (i+1)) ≤ w := (Real.sqrt_le_iff.mpr ⟨hw'.le,
        (r.increasing (Nat.le_succ_of_le hi) hj).trans_eq hw⟩)
      have hu : Decay.Prepared (change f r hG hn d z i).U w (coneFee*(64*s.M/n^2)) :=
        cone_correction hG s.nonneg (r.pos (i+1)) hn ht (f.m i l z) (f.range i l z)
      rw [Nat.cast_succ,add_mul,one_mul]
      intro ψ k hs hl
      exact Decay.Prepared.add (ih (Nat.le_of_succ_le hi)) hu hs hl
  have hM := s.nonneg
  have hcost : (j:ℝ)*(64*s.M/n^2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj.le).trans r.count) (by positivity)).trans fit.loss
  intro ψ k hs hl
  refine Decay.Prepared.mono (hh j le_rfl) ?_ hs hl
  rw [mul_left_comm]
  exact mul_le_of_le_one_right coneFee_pos.le hcost

end Critical.Shield.Prescribed.Phi
