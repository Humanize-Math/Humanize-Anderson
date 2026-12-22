import Critical.OriginTouchUnified
import PaperAlignment.ShapeChordSample

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance segovBeamTouchSummaryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance segovBeamTouchSummaryTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 720000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (η χ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Shield.Method.Paths

theorem segment_peak_moment {n : ℕ} (hn : 0 < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {i : Cutoff}, 1 ≤ i.length → 16416 ≤ Real.exp i.length →
      i.ε * (2*(max η.radius χ.radius+3)) < 1 → ∀ {t g : ℝ}, 0 < t → 0 < g →
      g*Real.sqrt i.length ≤ 16 → ∀ {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1),
      eLpNorm (peak (TwoLoop.Return.FinitePart.segment η χ s hs) W i t g) (n:ℝ≥0∞) μ ≤
        ENNReal.ofReal (B*(t/i.ε^2)) := by
  obtain ⟨B,hB,hb⟩ := peak_moment η W hn
  obtain ⟨C,hC,hc⟩ := peak_moment χ W hn
  refine ⟨B+C,by positivity,?_⟩
  intro i hi he hρ t g ht hg hu s hs
  have hp := i.positive
  have hr := hb hi he (lt_of_le_of_lt (by gcongr; exact le_max_left _ _) hρ) ht hg hu
  have hr' := hc hi he (lt_of_le_of_lt (by gcongr; exact le_max_right _ _) hρ) ht hg hu
  refine le_trans (b := eLpNorm (peak η W i t g + peak χ W i t g) (n:ℝ≥0∞) μ) ?_ ?_
  · apply eLpNorm_mono_ae
    filter_upwards [Critical.Shape.sample_segment η χ hp hs W] with z hz
    rw [Pi.add_apply,Real.norm_of_nonneg (peak_nn _ W i ht hg _),
      Real.norm_of_nonneg (add_nonneg (peak_nn _ W i ht hg _) (peak_nn _ W i ht hg _))]
    unfold peak
    rw [hz,Critical.Shape.shapeNoise,← mul_add,← mul_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hg.le) ht.le
    rw [smul_sub,← add_sub_assoc,add_sub_right_comm,show η.sample W i.ε z - s • η.sample W i.ε z = (1-s) • η.sample W i.ε z by rw [sub_smul,one_smul]]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
          exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1))
      (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hs.2))
  · rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_add_le (peak_measurable η W i _ _).aestronglyMeasurable
      (peak_measurable χ W i _ _).aestronglyMeasurable (by exact_mod_cast (show 1 ≤ n from hn))).trans
        (add_le_add hr hr')

theorem segment_envelope :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {i : Cutoff}, 1 ≤ i.length → 16416 ≤ Real.exp i.length →
      i.ε * (2*((Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ).radius+3)) < 1 → i.ε * (2*(ψ.radius+3)) < 1 →
      ∀ {t g : ℝ}, 0 < t → 0 < g → g*Real.sqrt i.length ≤ 16 → t/i.ε^2 ≤ A →
      ∃ Λ : Ω → ℝ, Bulk P Λ A ∧
        (∀ z, t*‖freeNoise (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i g z‖ ≤ Λ z) ∧ (∀ z, t*‖freeNoise ψ W i g z‖ ≤ Λ z) := by
  obtain ⟨B,hB,hb⟩ := segment_peak_moment η χ W (by decide : 0 < (12:ℕ))
  obtain ⟨C,hC,hc⟩ := peak_moment ψ W (by decide : 0 < (12:ℕ))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1+B+C)] with A ha ha'
  intro tₛ htₛ i hL he hi hj t g ht hg hu hs
  let X := peak (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i t g
  let Y := peak ψ W i t g
  have hx : Measurable X := peak_measurable (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i _ _
  have hy : Measurable Y := peak_measurable ψ W i _ _
  have h₀ (z) : 0 ≤ X z := peak_nn (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i ht hg z
  have h₁ (z) : 0 ≤ Y z := peak_nn ψ W i ht hg z
  let F : Ω → ℝ := fun _ => 1
  let Λ := F+X+Y
  have hh (z) : 1+X z+Y z = Λ z := rfl
  refine ⟨Λ,bulk_of ha ((measurable_const.add hx).add hy) (fun z => ?_) ?_,
    fun z => (peak_bound (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i ht hg z).trans ?_,fun z => (peak_bound ψ W i ht hg z).trans ?_⟩
  · rw [← hh]
    linarith only [h₀ z,h₁ z]
  · have hi' := i.positive
    have hu' : eLpNorm F ((12:ℕ):ℝ≥0∞) μ = ENNReal.ofReal 1 := by
      unfold F
      rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
      simp
    have hf : Measurable F := measurable_const
    refine (eLpNorm_add_le (hf.add hx).aestronglyMeasurable hy.aestronglyMeasurable
      (by norm_num)).trans ((add_le_add
        ((eLpNorm_add_le hf.aestronglyMeasurable hx.aestronglyMeasurable
          (by norm_num)).trans (add_le_add hu'.le (hb hL he hi ht hg hu htₛ)))
        (hc hL he hj ht hg hu)).trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have ha₀ := zero_le_one.trans ha
    linarith only [mul_le_mul_of_nonneg_left hs hB.le,mul_le_mul_of_nonneg_left hs hC.le,
      mul_le_mul_of_nonneg_right ha' ha₀,ha]
  · rw [← hh]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (h₁ z))
  · rw [← hh]
    exact le_add_of_nonneg_left (add_nonneg zero_le_one (h₀ z))

theorem segment_summary {F₀ U₀ : ℝ} (hd : 0 < D) (hk : 0 < κ)
    (hc : 0 ≤ C) (hJ : 0 ≤ J) (hK : 0 < K) (hU : 0 ≤ U₀) (L₀ : ℝ) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {i : Cutoff} {y : Contact Ω δ} {γ c w N : ℝ}
      {j : ℕ} {T' : Ω → Tape (j+1)} {S : Tape j → Op} {H₁ : ℝ},
      1 ≤ i.length → 16416 ≤ Real.exp i.length →
      i.ε * (2*((Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ).radius+3)) < 1 → i.ε * (2*(ψ.radius+3)) < 1 →
      1 ≤ A*γ^2 → 0 < γ → γ^2 ≤ 64/A → γ*Real.sqrt i.length ≤ 16 →
      1 ≤ y.S^2/i.ε^4 → y.S^2/i.ε^4 ≤ A^(1/8:ℝ) →
      1 ≤ N → A ≤ 2*N → w ≤ 1 →
      Joint (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) ψ W i y γ c (amplitudeSq i y.S γ) V F₀ J →
      Frame y w (B*A) C κ → Rapid (y.a.shortGreen y.s) w U₀ κ →
      Measurable T' → SeparateTape P T' (D*w) →
      (∀ z, back (T' z) 0 = (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ).sample W i.ε z) → (∀ z, front (T' z) 0 = ψ.sample W i.ε z) →
      Beam S w H₁ D κ → H₁ ≤ L₀*A^2 → (∀ z, S (back (T' z)) = liftOp y z) →
      Fee P w (N^(1/100:ℝ)*(amplitudeSq i y.S γ)^2/K)
        (pricePair (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i y ψ γ c unitVector unitVector) := by
  filter_upwards [segment_envelope η χ W ψ,local_tail ψ W,
    distant_tail (tailCost B C U₀ δ) hk,
    read_distant (scalarCost L₀ U₀ J) D 10 hk,
    row_budget (pairCost δ V F₀ J) κ hK,eventually_ge_atTop (1:ℝ)] with
      A henv hrare htail hd₀ hrow hA
  intro tₛ htₛ i y γ c w N j T' S H₁ hi hi' hφ hψ hg hg' hg'' hg₀ ha hu hN ha' hw'
    hh hf hr ht hs hp hq h hx hX
  have hw := hf.lower
  have hv := hh.core.cost
  have hz := hh.side.cost
  have hδ := y.pos
  have hp₀ := zero_lt_one.trans_le hA
  have he : (y.S/i.ε^2)^2 ≤ A^(1/8:ℝ) := by
    rw [div_pow,← pow_mul];exact hu
  have h₀ : y.S/i.ε^2 ≤ A := by
    apply le_of_sq_le_sq _ hp₀.le
    exact he.trans ((Real.rpow_le_rpow_of_exponent_le hA
      (show (1/8:ℝ) ≤ ((2:ℕ):ℝ) by norm_num)).trans_eq (Real.rpow_natCast _ _))
  obtain ⟨Λ,hl,hY,hZ⟩ := henv htₛ hi hi' hφ hψ y.positive hg' hg₀ h₀
  have h₁ : Rare P (source ψ W i y.S γ) A w := by
    rw [hf.time] at he ⊢
    exact hrare hψ hw hg' hg'' he
  let E := amplitudeSq i y.S γ
  have heq : E = γ^2*(y.S^2/i.ε^4) := by unfold E amplitudeSq;ring
  have he' : 1 ≤ E*A := by
    rw [heq,mul_comm _ A,← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hg ha
  have he₀ := pos_of_mul_pos_left (zero_lt_one.trans_le he') hp₀.le
  have hm := hh.core.mass.trans (mul_le_of_le_one_right hJ hh.core.small)
  have hu₀ := locality hl ht hp hq hY hZ h hX hf.time hU hk hr hh.core.norm hm
  have hc' := pair_one (J:=J) hδ hv hz
  obtain ⟨h₄,h₅⟩ := hd₀ hg ha hc' (scalar_growth hU hJ hA h.cost hx)
  rw [← heq] at h₅
  have hcost := htail (tail_nn hf.cost hc hU hδ) (tail_growth hU hA) he'
  have hn := zero_lt_one.trans_le hN
  have hrs : 0 ≤ scalarCost H₁ U₀ J*A^6 := mul_nonneg (scalar_nn h.cost hU hJ) (by positivity)
  exact board hu₀ hw hw' hd hrs hk (mul_nonneg (zero_le_one.trans hc') (sq_nonneg _))
    hs (fun hx hy => hh.pair hl hf hU hr hY hZ h₁ hcost he₀ hx hy)
    (cell_sum (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i y ψ γ c) h₄ h₅ (by positivity) (hrow hN ha')

theorem segment_unified {F₀ U₀ : ℝ} (hd : 0 < D) (hk : 0 < κ)
    (hv : 0 ≤ V) (hz : 0 ≤ F₀) (hc : 0 ≤ C) (hJ : 0 ≤ J) (hK : 0 < K) (hU : 0 ≤ U₀) (L₀ : ℝ) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {i : Cutoff} {y : Contact Ω δ} {γ c w N : ℝ}
      {j : ℕ} {T' : Ω → Tape (j+1)} {S : Tape j → Op} {H₁ : ℝ},
      1 ≤ i.length → 16416 ≤ Real.exp i.length →
      i.ε * (2*((Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ).radius+3)) < 1 → i.ε * (2*(ψ.radius+3)) < 1 →
      1 ≤ A*γ^2 → 0 < γ → γ^2 ≤ 64/A → γ*Real.sqrt i.length ≤ 16 →
      1 ≤ y.S^2/i.ε^4 → y.S^2/i.ε^4 ≤ A^(1/8:ℝ) →
      1 ≤ N → A ≤ 2*N → w ≤ 1 →
      Joint (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) ψ W i y γ c (amplitudeSq i y.S γ) V F₀ J →
      Frame y w (B*A) C κ → Rapid (y.a.shortGreen y.s) w U₀ κ →
      Measurable T' → SeparateTape P T' (D*w) →
      (∀ z, back (T' z) 0 = (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ).sample W i.ε z) → (∀ z, front (T' z) 0 = ψ.sample W i.ε z) →
      Beam S w H₁ D κ → H₁ ≤ L₀*A^2 → (∀ z, S (back (T' z)) = liftOp y z) →
      Fee P w (N^(1/100:ℝ)*(amplitudeSq i y.S γ)^2/K)
        (pricePair (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i y ψ γ c unitVector unitVector) ∧
      Fee P w (N^(1/100:ℝ)*(amplitudeSq i y.S γ)/K)
        (massPair (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i y γ unitVector unitVector) ∧
      Fee P w (N^(1/100:ℝ)*Real.sqrt (amplitudeSq i y.S γ)/K)
        (target (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i y ψ γ c unitVector unitVector) := by
  let L₁ := scalarCost L₀ U₀ 0
  let L₂ := scalarCost L₀ U₀ J
  filter_upwards [segment_envelope η χ W ψ,segment_summary (δ:=δ) (B:=B) (V:=V) (F₀:=F₀)
      η χ W ψ hd hk hc hJ hK hU L₀,
    fees (P:=P) hd hk L₁ hK (mass_one (δ:=δ) (J:=J) hv),
    fees (P:=P) hd hk (L₂+L₂) hK (trial_one (J:=J) hv hz),eventually_ge_atTop (1:ℝ)] with
      A henv hp₀ hm₀ ht₀ hA
  intro tₛ htₛ i y γ c w N j T' S H₁ hi hi' hφ hψ hg hg' hg'' hg₀ ha hu hN ha' hw'
    hh hf hr ht hs hp hq h hx hX
  refine ⟨hp₀ htₛ hi hi' hφ hψ hg hg' hg'' hg₀ ha hu hN ha' hw' hh hf hr ht hs hp hq h hx hX,?_⟩
  have hw := hf.lower
  have hp₁ := zero_lt_one.trans_le hA
  have h₀ : y.S/i.ε^2 ≤ A := by
    apply le_of_sq_le_sq _ hp₁.le
    rw [div_pow,← pow_mul]
    exact hu.trans ((Real.rpow_le_rpow_of_exponent_le hA
      (show (1/8:ℝ) ≤ ((2:ℕ):ℝ) by norm_num)).trans_eq (Real.rpow_natCast _ _))
  obtain ⟨Λ,hl,hY,hZ⟩ := henv htₛ hi hi' hφ hψ y.positive hg' hg₀ h₀
  let E := amplitudeSq i y.S γ
  have heq : E = γ^2*(y.S^2/i.ε^4) := by unfold E amplitudeSq;ring
  have he' : 1 ≤ A*E := by
    rw [heq,← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hg ha
  have he₀ := pos_of_mul_pos_right (zero_lt_one.trans_le he') hp₁.le
  have hm := hh.core.mass.trans (mul_le_of_le_one_right hJ hh.core.small)
  have he₂ : E^2 ≤ E := pow_le_of_le_one he₀.le hh.core.small (by decide)
  have he₃ : E ≤ Real.sqrt E := (Real.le_sqrt he₀.le he₀.le).mpr he₂
  constructor
  · have hm₁ := mass_locality hl ht hp hY h hX hf.time hU hk hr hh.core.norm
    have hu₁ : massLocal H₁ U₀*A^6 ≤ L₁*A^10 :=
      (mul_le_mul_of_nonneg_right (mass_local_le h.cost hU) (by positivity)).trans
        (scalar_growth hU (J:=0) le_rfl hA h.cost hx)
    exact hm₀ he' he₂ (mul_nonneg (mass_local_nn h.cost hU) (by positivity)) hu₁
      hN ha' hw hw' hs hm₁ (fun hf' hg' => mass_rms hh.core hf.time he₀ hf' hg')
      (mass_sum (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i y γ)
  · have ht₁ := target_locality hl ht hp hq hY hZ h hX hf.time hU hk hr hh.core.norm hm
    have he₁ := scalar_growth hU hJ hA h.cost hx
    have hb := h.cost
    have h₁ := scalar_nn hb hU hJ
    have hx' := ((mul_le_mul_of_nonneg_right (first_le (B:=H₁) hU hJ)
      (by positivity : 0 ≤ A^6)).trans he₁)
    exact ht₀ he' (he₂.trans he₃) (by positivity)
      ((add_le_add hx' he₁).trans_eq (add_mul L₂ L₂ (A^10)).symm) hN ha' hw hw' hs ht₁
      (fun hf' hg' => trial_cell hh hf.time (Real.sqrt_pos.mpr he₀) (Real.sq_sqrt he₀.le).symm hf' hg')
      (target_sum (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) ψ W i y γ c)

end Touch
end Residual
end Critical.Trajectory.FirstContact.Outer
