import Critical.RadialSymbols

/-! Operator-norm control of screened inverses at a fixed radius.
The screen may either follow the two principal matrices or be held
at a common reference matrix. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000

open RealAxis.HeatSymbol
variable {G H : KineticMatrix} {ε M C : ℝ}

private def diag (G : KineticMatrix) (a : RealAxis.HeatSymbol) (s : ℝ) (k : Grid 4) :=
  matrixSymbol G k + correctionSymbol (time s) (a.ω k)

private theorem diag_le (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (s : ℝ)
    {a b : RealAxis.HeatSymbol} (hs : a = b ∨ (a = matrixHeat G hG ∧ b = matrixHeat H hH))
    (k : Grid 4) : diag G a s k ≤ (1+8*ε)*diag H b s k := by
  rcases hs with rfl|⟨rfl,rfl⟩
  · have hb := (matrixHeat H hH).lower k
    change 1 + frequency k ≤ 2*matrixSymbol H k at hb
    have hh : frequency k ≤ 2*matrixSymbol H k := by linarith only [hb]
    unfold diag
    linarith only [(abs_le.mp (matrixSymbol_change he h k)).2,
      mul_le_mul_of_nonneg_left hh he,
      mul_nonneg he (correctionSymbol_pos (time_pos s) (a.pos k)).le]
  exact symbol_le hG hH (time_pos s) he h k

private theorem diag_repr (hG : matrixCube G (1/8)) (a : RealAxis.HeatSymbol)
    (s : ℝ) (u : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (a.screened s (matrixKinetic G hG).D u) k =
      (diag G a s k : ℂ) * (torusOperatorFourierBasis 1).repr (u : UnitTorusL2) k := by
  rw [screened_apply,map_add,lp.coeFn_add,Pi.add_apply,matrixKinetic_repr,L,
    torusFourierMultiplier_repr,diag,Complex.ofReal_add,add_mul]

theorem screened_change (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (s : ℝ)
    {a b : RealAxis.HeatSymbol} (hs : a = b ∨ (a = matrixHeat G hG ∧ b = matrixHeat H hH))
    (u : UnitTorusDomain) :
    ‖a.screened s (matrixKinetic G hG).D u - b.screened s (matrixKinetic H hH).D u‖ ≤
      8*ε*‖b.screened s (matrixKinetic H hH).D u‖ := by
  let f (k : Grid 4) : ℂ := ↑((diag G a s k - diag H b s k) / diag H b s k)
  have hc : 0 ≤ 8*ε := by positivity
  have hp (k) : 0 < diag H b s k := add_pos ((matrixHeat H hH).pos k)
    (correctionSymbol_pos (time_pos s) (b.pos k))
  have hf (k) : ‖f k‖ ≤ 8*ε := by
    unfold f
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (hp k),div_le_iff₀ (hp k)]
    have hl := diag_le hG hH he h s hs k
    have hr := diag_le hH hG he (fun i j => by rw [abs_sub_comm]; exact h i j) s
      (a := b) (b := a) (hs.imp Eq.symm And.symm) k
    refine abs_sub_le_iff.mpr ⟨by linarith only [hl],?_⟩
    rcases le_total (diag G a s k) (diag H b s k) with hh|hh
    · linarith only [hr,mul_le_mul_of_nonneg_left hh he]
    exact (sub_nonpos.mpr hh).trans (mul_nonneg hc (hp _).le)
  let T : UnitTorusOperator := torusFourierMultiplier f hc hf
  have ht : a.screened s (matrixKinetic G hG).D u - b.screened s (matrixKinetic H hH).D u =
      T (b.screened s (matrixKinetic H hH).D u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [map_sub,lp.coeFn_sub,Pi.sub_apply,diag_repr,T,torusFourierMultiplier_repr,
      f,← mul_assoc,← Complex.ofReal_mul,div_mul_cancel₀ _ (hp k).ne',Complex.ofReal_sub,sub_mul]
  rw [ht]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (torusFourierMultiplier_norm_le f hc hf) (norm_nonneg _))

variable {Z : Type} [MeasurableSpace Z] {d e : Sample Z} {z : Z}
    {R Q : Operator} {s : ℝ}

private theorem separate {a : RealAxis.HeatSymbol}
    (hG : matrixCube G (1/8)) (hd : d.ref.D = (matrixKinetic G hG).D)
    (u : UnitTorusDomain) : a.screened s (d.A z) u =
      a.screened s (matrixKinetic G hG).D u + d.V z (u:UnitTorusL2) := by
  rw [screened_apply,screened_apply,d.apply,hd,add_right_comm]

theorem inverse_compare (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hd : d.ref.D = (matrixKinetic G hG).D) (he : e.ref.D = (matrixKinetic H hH).D)
    (hp : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (hv : ‖d.V z - e.V z‖ ≤ ε)
    (hm : ‖e.V z‖ ≤ M) {a b : RealAxis.HeatSymbol}
    (hs : a = b ∨ (a = matrixHeat G hG ∧ b = matrixHeat H hH))
    (hr : IsDomainInverse (a.screened s (d.A z)) R)
    (hq : IsDomainInverse (b.screened s (e.A z)) Q) (hR : ‖R‖ ≤ C) (hQ : ‖Q‖ ≤ C) :
    ‖R-Q‖ ≤ C*(8*(1+M*C)+C)*ε := by
  have hC := (norm_nonneg _).trans hR
  have hM := (norm_nonneg _).trans hm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro f
  let u : UnitTorusDomain := ⟨Q f,hq.inDomain _⟩
  have hu : ‖(u:UnitTorusL2)‖ ≤ C*‖f‖ := (Q.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have hs' : b.screened s (e.A z) u = f := hq.apply_inverse _
  have hi : b.screened s (matrixKinetic H hH).D u = f - e.V z (u:UnitTorusL2) :=
    eq_sub_of_add_eq (by rwa [← separate hH he])
  have hb : ‖b.screened s (matrixKinetic H hH).D u‖ ≤ (1+M*C)*‖f‖ := by
    rw [hi,add_mul,one_mul,mul_assoc]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (((e.V z).le_opNorm _).trans
      (mul_le_mul hm hu (norm_nonneg _) hM)))
  have ht : ‖a.screened s (d.A z) u - b.screened s (e.A z) u‖ ≤
      (8*(1+M*C)+C)*ε*‖f‖ := by
    rw [separate hG hd,separate hH he,add_sub_add_comm,← ContinuousLinearMap.sub_apply]
    apply (norm_add_le _ _).trans
    exact (add_le_add ((screened_change hG hH hp h s hs u).trans
      (mul_le_mul_of_nonneg_left hb (by positivity)))
      (((d.V z-e.V z).le_opNorm _).trans (mul_le_mul hv hu (norm_nonneg _) hp))).trans_eq
       (by ring)
  have hh : Q f = R (a.screened s (d.A z) u) := (hr.inverse_apply u).symm
  rw [hs',norm_sub_rev] at ht
  rw [ContinuousLinearMap.sub_apply,hh,← map_sub]
  exact ((R.le_opNorm _).trans (mul_le_mul hR ht (norm_nonneg _) hC)).trans_eq (by ring)

theorem inverse_lip (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hd : d.ref.D = (matrixKinetic G hG).D) (he : e.ref.D = (matrixKinetic H hH).D)
    (hp : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (hv : ‖d.V z - e.V z‖ ≤ ε)
    (hm : ‖e.V z‖ ≤ M)
    (hr : IsDomainInverse ((matrixHeat G hG).screened s (d.A z)) R)
    (hq : IsDomainInverse ((matrixHeat H hH).screened s (e.A z)) Q)
    (hR : ‖R‖ ≤ C) (hQ : ‖Q‖ ≤ C) :
    ‖R-Q‖ ≤ C*(8*(1+M*C)+C)*ε :=
  inverse_compare hG hH hd he hp h hv hm (.inr ⟨rfl,rfl⟩) hr hq hR hQ

end Critical.Shield.VaryMatrix
