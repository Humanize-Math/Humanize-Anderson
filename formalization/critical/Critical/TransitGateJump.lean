import Critical.TransitGatePair
import Critical.ResetFlow

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitGateJumpInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm


variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {s δ N n β L M : ℝ}


open Reset Decay

private theorem scale_jump {a x : ℝ} (hs : 0 < s) (hu : s ≤ 1) (ha : 0 ≤ a)
    (hx : |x| ≤ s^2*a) :
    |(cutoffGreenSymbol s 1)⁻¹^2*x| ≤ 4*a := by
  let G := 1-Real.exp (-s)
  have he : cutoffGreenSymbol s 1 = G := by
    simp only [cutoffGreenSymbol,freeHeatSymbol,mul_one,div_one]
    rfl
  have hg : 0 < G := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have hl : s ≤ 2*G := by
    have hh : (s+1)*Real.exp (-s) ≤ 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      exact Real.add_one_le_exp _
    refine le_trans (b := (s+1)*G) ?_ (mul_le_mul_of_nonneg_right (by linarith only [hu]) hg.le)
    unfold G
    linarith only [hh]
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _),inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hg)]
  refine hx.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hl 2) ha).trans_eq ?_)
  ring

private theorem response_le {b : Sample Z} {z : Z}
    (p : Stage Screen.iso (b.A z) s δ) (hd : 0 < δ) :
    ‖((s:ℂ)⁻¹) • p.R zeroMode‖ ≤ 1/δ := by
  have hs := p.pos
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hs.le,inv_mul_le_iff₀ hs]
  refine (p.R.le_opNorm _).trans ?_
  rw [zeroMode_unit,mul_one,mul_one_div]
  exact p.inverse_bound hd

private theorem trivial_good {C : ℝ} {w : Z → UnitTorusL2} (hc : 0 ≤ C)
    (h : C ≤ Real.exp (β*L/200)) (hh : ∀ z, Spatial.RMS (w z) (Real.sqrt s) C) :
    GoodRMS μ w s β L := by
  refine ⟨∅,MeasurableSet.empty,by rw [measureReal_empty]; exact (Real.exp_pos _).le,?_⟩
  intro z _ x
  exact (hh z x).trans (mul_le_mul
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith only [Real.sqrt_nonneg s]) 4)
    h hc (by positivity))

theorem gate_jump (μ : Measure Z) [IsProbabilityMeasure μ]
    (hd : 0 < δ) (hp : 0 < β) (hb : β ≤ 1) (hm : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ {s n : ℝ} (ht : 0 < s) (hn : 0 < n),
    1 ≤ n → n ≤ L → β*L/2 ≤ depth s → depth s ≤ 3*L →
    s ≤ 1 → 2*Real.pi*Real.sqrt s ≤ 1 →
    ∀ {k : ℕ} (a : CellsData Z k), (∫ z, Reset.weight (a.m z) ∂μ) ≤ Reset.price s →
    ∀ (b d : Sample Z) {G : KineticMatrix} (hG : matrixCube G (1/8)),
    b.ref.D = (matrixKinetic G hG).D →
    (∀ z, Prepared (b.V z) (Real.sqrt s) heatCost) →
    (∀ z, Nonempty (Stage Screen.iso (b.A z) s δ)) →
    (∀ z, Nonempty (Stage Screen.iso (d.A z) s δ)) →
    (∀ z v, d.A z v = b.A z v + Screen.correction M s (MeanPath.Sync.heat ht hn)
      (Screen.multiplication (a.m z)) (v:UnitTorusL2)) →
    |faceRead μ b s - faceRead μ d s| ≤ Real.exp (-(β*L)/60)/32 := by
  obtain ⟨C,hC,h⟩ := end_rms hd (show 0 ≤ heatCost by unfold heatCost; positivity)
  filter_upwards [paid_rms (μ := μ) hp, total_charge hp (128*M) (1/δ),
    eventually_poly (show 0 < β/200 by positivity) 0 C, eventually_ge_atTop (1:ℝ)]
    with L hR hcost hlarge hL
  intro s n ht hn h₁ hl hk hu hs hπ k a hprice b d G hG he hb' hp' hd' hstep
  let p := fun z => (hp' z).some
  let p' := fun z => (hd' z).some
  let f (z : Z) := (s:ℂ)⁻¹ • (p z).R zeroMode
  have hF : GoodRMS μ f s β L := by
    refine trivial_good hC ?_ ?_
    · rwa [pow_zero,mul_one,div_mul_eq_mul_div] at hlarge
    intro z
    have hu' := h (Real.sqrt_pos.mpr ht) (Real.sqrt_le_iff.mpr
      ⟨zero_le_one,by simpa using hs⟩) hπ b z hG he (hb' z)
    rw [Real.sq_sqrt ht.le] at hu'
    exact hu' (p z)
  obtain ⟨F,hI,hf,hg⟩ := hR ht hn (div_le_one_of_le₀ (hs.trans (one_le_pow₀ h₁))
    (sq_nonneg _)) hl hk f _ (fun z => response_le (p z) hd) hF a hprice
  have h₀ := zero_lt_one.trans_le hL
  have hm' : 0 ≤ M/s := div_nonneg hm ht.le
  have hcost' : 4*(M*loss β L (1/δ)) ≤ Real.exp (-(β*L)/60)/32 := by
    have hc : 0 ≤ loss β L (1/δ) := by unfold Reset.loss; positivity
    linarith only [hcost,mul_le_mul_of_nonneg_right hL (mul_nonneg hm hc)]
  rw [faceRead,faceRead,← mul_sub,sub_sub_sub_cancel_right,
    ← integral_sub (face_int p hd) (face_int p' hd)]
  refine le_trans (scale_jump ht hs (show 0 ≤ M*loss β L (1/δ) by unfold Reset.loss; positivity) ?_)
    hcost'
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hI.const_mul (s^2*(M/s))) ?_).trans ?_
  · filter_upwards with z
    rw [Real.norm_eq_abs,faceGreen_eq (p z),faceGreen_eq (p' z)]
    exact (gate_pair (p z) (p' z) hd hm (Screen.multiplication_mask _ (a.range z))
      zeroMode (hstep z)).trans (mul_le_mul_of_nonneg_left (hf z)
        (mul_nonneg (sq_nonneg _) hm'))
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hg.trans (price_bound ht hp hb h₀ hk hu _))
    (mul_nonneg (sq_nonneg _) hm')).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Method

