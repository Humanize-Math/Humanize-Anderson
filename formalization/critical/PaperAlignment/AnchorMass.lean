import PaperAlignment.StayPhysical

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance anchorMassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
open private abs_sum_diag from Critical.ClockDet

/-- The parameter xₐ uses the prescribed reference matrix. -/
theorem reference_corridor {i : Cutoff} {G : KineticMatrix}
    (hG : matrixCube G (1/128)) (hx : |i.y*Real.sqrt G.det/i.length - 1| ≤ 1/4) :
    Record.Corridor i.length i := by
  let V : KineticMatrix := G - 1
  have hi := i.length_pos
  have hv : ∀ a b, |V a b| ≤ 1/128 := hG
  have hd := TwoLoop.Endpoint.sqrt_det_remainder (V:=V) (by norm_num) (by norm_num) hv
  rw [show 1 + V = G by unfold V; abel] at hd
  have htr : |V.trace| ≤ 4*(1/128) := by
    simpa only [Matrix.trace,Matrix.diag_apply,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
      using abs_sum_diag (v:=fun j => V j j) (fun j => hv j j) Finset.univ
  have hl : 3/4 ≤ Real.sqrt G.det := by linarith only [abs_le.mp hd,abs_le.mp htr]
  have hu : Real.sqrt G.det ≤ 5/4 := by linarith only [abs_le.mp hd,abs_le.mp htr]
  have hy : 0 ≤ i.y := by rw [i.reciprocal]; positivity
  obtain ⟨hl',hu'⟩ := abs_le.mp hx
  have hl'' := (le_div_iff₀ i.length_pos).mp (le_sub_iff_add_le.mp hl')
  have hu'' := (div_le_iff₀ i.length_pos).mp (sub_le_iff_le_add.mp hu')
  refine ⟨rfl,?_,?_⟩
  · linarith only [hl'',mul_le_mul_of_nonneg_left hu hy,hi]
  · linarith only [hu'',mul_le_mul_of_nonneg_left hl hy,hi]


/-- Outer localization holds on a fixed matrix cube. There is no
proximity condition between the two matrices for this part. -/
theorem T_anchor_mass :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧ ∀ F : C(UnitTorus, ℝ),
      ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ i : Cutoff, i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ) →
      ∀ Gₐ : KineticMatrix, matrixCube Gₐ (1/128) →
      |i.y*Real.sqrt Gₐ.det/i.length - 1| ≤ 1/4 →
      ∀ G : KineticMatrix, (∀ a b, G a b = G b a) →
      ∀ (hG : matrixCube G (1/8)) (c : ℝ),
      (∃ R : Ω → UnitTorusOperator, ∀ᵐ z ∂(P : Measure Ω),
        IsDomainInverse (matrixHamiltonian W φ i c G hG z) (R z)) ∧
      ∀ R : Ω → UnitTorusOperator,
      (∀ᵐ z ∂(P : Measure Ω), IsDomainInverse (matrixHamiltonian W φ i c G hG z) (R z)) →
      δ ≤ 1 - M P (realEntry R (Outer.testVector F)) →
        |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2/2 ∧ |c| ≤ 2*Real.exp (2*i.length) := by
  refine ⟨2*(Outer.threshold φ+1),by linarith [Outer.threshold_nonneg φ],?_⟩
  intro F hs δ hδ
  have hf := StayProbe.of_C16 hs (Outer.testVector_ae F)
  obtain ⟨N,hn⟩ := eventually_atTop.mp
    ((Outer.recorded_localization_three φ W hf hδ).and (Outer.fixed_mass_box φ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)] with n hn'
  intro i hi Gₐ hₐ hx G hsym hG c
  obtain ⟨hm,hbox⟩ := hn i.length (hn'.trans hi.1)
  have hcorr := reference_corridor hₐ hx
  let p := Outer.unrestrictedPoint i c G hsym hG hcorr
  refine ⟨⟨RecordContour.original p φ W,p.original_inverse φ W⟩,?_⟩
  intro R hR hd
  have eq (L : ℝ) (hL : |c| ≤ L*Real.exp (2*i.length)) :
      let y : Record.Point i.length L := ⟨i,c,G,hsym,fun a b _ => hG a b,hcorr,hL⟩
      M P (realEntry (RecordContour.original y φ W) (Outer.testVector F)) =
        M P (realEntry R (Outer.testVector F)) := by
    intro y
    apply integral_congr_ae
    filter_upwards [y.original_inverse φ W,hR] with z hr hi'
    have he : RecordContour.original y φ W z = R z := hr.unique hi'
    rw [realEntry,he,realEntry]
  have hD : δ ≤ 1 - M P (realEntry (RecordContour.original p φ W) (Outer.testVector F)) := by
    rw [show M P (realEntry (RecordContour.original p φ W) (Outer.testVector F)) =
      M P (realEntry R (Outer.testVector F)) from eq _ p.mass]
    exact hd
  have hmass := hm p hD
  have hfix := hbox i hcorr c hmass
  refine ⟨hmass.trans_eq ?_,hfix⟩
  change (Outer.threshold φ+1)*(coupling i.strength i.ε)^2/i.ε^2 = _
  rw [inv_pow,div_eq_mul_inv]
  ring

end Critical.Shield.Method
