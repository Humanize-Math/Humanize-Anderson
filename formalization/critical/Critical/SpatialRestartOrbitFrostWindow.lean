import Critical.SpatialRestartMacroRestore
import Critical.TangentDuoJoint
import Critical.SpatialRestartOrbitFrostEntry
import Critical.SpatialRestartOrbitFrostTrace
import Critical.TangentDuoWide
import Critical.TangentSlotReach
import Critical.TangentSlotSides
noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open MeasureTheory ProbabilityTheory Set
set_option maxHeartbeats 600000

variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α]
  {μ : Measure α} [IsProbabilityMeasure μ] {S : Set α}
  {A B D K C P : ℝ} {Y : α → ℂ}

/-- Keep the two endpoint estimates separate.  The uniform part pays the
fourth root of the exceptional probability without a loss of exponent. -/
structure FrostGuard (μ : Measure α) (Y : α → ℂ) (D K : ℝ) : Prop where
  measured : AEStronglyMeasurable Y μ
  pos : 0 ≤ D
  shield : ∃ Z : α → ℝ, Bound μ 128 Z K ∧ ∀ᵐ z ∂μ, ‖Y z‖ ≤ D + Z z

theorem FrostGuard.splice (h : FrostGuard μ Y D K) (hs : MeasurableSet S)
    (hp : μ.real Sᶜ ≤ Real.exp (-128*P))
    (hf : Capped (μ.restrict S) 4 Y B) (hC : B+D*Real.exp (-32*P)+K*Real.exp (-31*P) ≤ C) :
    Bound μ 4 Y C := by
  obtain ⟨Z,hZ,hz⟩ := h.shield
  have he : Bound (μ.restrict Sᶜ) 4 (fun _ => D) (D*Real.exp (-32*P)) := by
    refine Bound.of_moment (by decide) (mul_nonneg h.pos (Real.exp_pos _).le)
      aestronglyMeasurable_const (integrable_const _) ?_
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
      Real.norm_of_nonneg h.pos,mul_pow,←Real.exp_nat_mul,mul_comm]
    refine mul_le_mul_of_nonneg_left (hp.trans_eq ?_) (by positivity)
    congr 1
    ring
  have hd : Bound (μ.restrict Sᶜ) 4 Z (K*Real.exp (-31*P)) := by
    refine (hZ.shorten (by decide : 4 ≤ 128) (by decide) Sᶜ).mono ?_
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
      measureReal_nonneg hp (by norm_num : (0:ℝ) ≤ 1/(4:ℕ)-1/(128:ℕ))).trans_eq ?_) hZ.pos
    rw [←Real.exp_mul]
    norm_num
    ring_nf
  have hg := (he.add hd (by decide)).major
    (h.measured.mono_measure (Measure.restrict_le_self (s:=Sᶜ))) (by
      filter_upwards [ae_restrict_of_ae hz] with z h'
      exact h'.trans (le_abs_self _))
  have hk := ((hf.bound (h.measured.mono_measure Measure.restrict_le_self)).indicator hs).add
    (hg.indicator hs.compl) (by decide)
  change Bound μ 4 (S.indicator Y + Sᶜ.indicator Y) (B+(D*Real.exp (-32*P)+K*Real.exp (-31*P))) at hk
  rw [Set.indicator_self_add_compl] at hk
  exact hk.mono (by linarith only [hC])

/-- The factor 32 in the price for a failed prefix is just sufficient
for the deterministic eighth-power bound on a replay derivative. -/
theorem frost_splice_cost {H Y₀ : ℝ} (ha : 1 ≤ A) (hh : 0 ≤ H) (hy : 0 ≤ Y₀) :
    let D := Real.exp ((8*H+100)*A)*Y₀
    let K := Real.exp ((2*H+64)*A)*Y₀
    let P := (H+510)*A/4
    (D+D)*Real.exp (-32*P)+(K+K)*Real.exp (-31*P) ≤ Real.exp (-320*A)*Y₀ := by
  intro D K P
  have ha' : 0 ≤ A := le_trans zero_le_one ha
  have hc : 4 ≤ Real.exp (320*A) := by
    linarith only [Real.add_one_le_exp (320*A),ha]
  have h₁ : D*Real.exp (-32*P) ≤ Real.exp (-640*A)*Y₀ := by
    unfold D
    rw [mul_right_comm,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by unfold P; linarith only [ha'])) hy
  have h₂ : K*Real.exp (-31*P) ≤ Real.exp (-640*A)*Y₀ := by
    unfold K
    rw [mul_right_comm,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by unfold P; linarith only [ha',mul_nonneg ha' hh])) hy
  have h₃ : 4*(Real.exp (-640*A)*Y₀) ≤ Real.exp (-320*A)*Y₀ := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
  linarith only [h₁,h₂,h₃]

structure FrostAccess (μ : Measure α) (S : Set α) (Y : α → ℂ) (A H Y₀ : ℝ) : Prop where
  large : 1 ≤ A
  nonneg : 0 ≤ H
  cost : 0 ≤ Y₀
  visible : MeasurableSet S
  tail : μ.real Sᶜ ≤ Real.exp (-(32*(H+511)*A))
  crude : FrostGuard μ Y (Real.exp ((8*H+100)*A)*Y₀) (Real.exp ((2*H+64)*A)*Y₀)

variable {H Y₀ : ℝ}

theorem FrostAccess.restore (h : FrostAccess μ S Y A H Y₀)
    (hf : Capped (μ.restrict S) 4 Y B) :
    Bound μ 4 Y (B+Real.exp (-320*A)*Y₀) := by
  refine h.crude.splice (P:=(H+510)*A/4) h.visible (h.tail.trans
    (Real.exp_le_exp.mpr (by linarith only [h.large]))) hf ?_
  have h₁ := mul_nonneg h.crude.pos (Real.exp_pos (-32*((H+510)*A/4))).le
  have h₂ := mul_nonneg h.crude.shield.choose_spec.1.pos (Real.exp_pos (-31*((H+510)*A/4))).le
  have he := frost_splice_cost h.large h.nonneg h.cost
  dsimp only at he
  linarith only [h₁,h₂,he]

variable [StandardBorelSpace α] {hm : m ≤ m₀}

theorem FrostGuard.pair (h : FrostGuard μ Y D K) :
    FrostGuard (law μ hm) (fun z => Y z.1 - Y z.2) (D+D) (K+K) := by
  have h₁ := first μ hm
  have h₂ := second μ hm
  refine ⟨(h.measured.comp_quasiMeasurePreserving h₁.quasiMeasurePreserving).sub
    (h.measured.comp_quasiMeasurePreserving h₂.quasiMeasurePreserving),add_nonneg h.pos h.pos,?_⟩
  obtain ⟨Z,hZ,hz⟩ := h.shield
  refine ⟨_,(hZ.lift _ h₁).add (hZ.lift _ h₂) (by decide),?_⟩
  filter_upwards [h₁.quasiMeasurePreserving.ae hz,h₂.quasiMeasurePreserving.ae hz] with z ha hb
  refine (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq ?_)
  change D+Z z.1+(D+Z z.2) = D+D+(Z z.1+Z z.2)
  ring

theorem frost_unsafe (hs : MeasurableSet S) :
    (law μ hm).real (S ×ˢ S)ᶜ ≤ 2*μ.real Sᶜ := by
  have hpre {F : α × α → α} (h : MeasurePreserving F (law μ hm) μ) :
      (law μ hm).real (F ⁻¹' Sᶜ) = μ.real Sᶜ := by
    unfold Measure.real
    rw [←Measure.map_apply h.measurable hs.compl,h.map_eq]
  have h : (S ×ˢ S)ᶜ ⊆ Prod.fst ⁻¹' Sᶜ ∪ Prod.snd ⁻¹' Sᶜ := by
    intro z hz
    by_cases h : z.1 ∈ S
    · exact Or.inr fun e => hz ⟨h,e⟩
    exact Or.inl h
  refine (measureReal_mono h).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [hpre (first μ hm),hpre (second μ hm),two_mul]


theorem FrostAccess.restore_pair (h : FrostAccess μ S Y A H Y₀)
    (hf : Capped ((law μ hm).restrict (S ×ˢ S)) 4 (fun v => Y v.1 - Y v.2) B) :
    Bound (law μ hm) 4 (fun v => Y v.1 - Y v.2) (B+Real.exp (-320*A)*Y₀) := by
  have he : (law μ hm).real (S ×ˢ S)ᶜ ≤ Real.exp (-128*((H+510)*A/4)) := by
    refine (frost_unsafe h.visible).trans ((mul_le_mul
      (show 2 ≤ Real.exp A by linarith only [Real.add_one_le_exp A,h.large]) h.tail
        measureReal_nonneg (Real.exp_pos _).le).trans ?_)
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [h.large]
  refine h.crude.pair.splice (h.visible.prod h.visible) he hf ?_
  rw [add_assoc]
  exact add_le_add (le_refl _) (frost_splice_cost h.large h.nonneg h.cost)

end Critical.Tangent.Even.Pieces.Twin
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostChargeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat

open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2


variable {A C δ t : ℝ} {w : Input} {s : Gauge W φ m B A} {j : ℕ}

open Tangent.Cubic.Warm
local notation "Op" => UnitTorusOperator
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def FrostPulseTest (h : s.Room w) (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j)
    (C δ : ℝ) : Prop :=
  let a := h.contact hj ht
  ∀ (hp : 0 < radiusTime t/512) (z : ℕ → Ω) x,
    let g := a.G z (physicalHeatVector hp x)
    ‖g‖ ≤ C/radiusTime t ∧
    ∀ R : ℝ, 0 ≤ R → ∃ u : UnitTorusDomain,
      Inside (u:H) x (R*Real.exp t) ∧
      ‖g-(u:H)‖ ≤ C/radiusTime t*Real.exp (-(δ*R))

theorem frost_pulse_tests (q : Plan β) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t → h.FrostPulseTest hj ht C δ := by
  obtain ⟨C,δ,hC,hδ,hf⟩ := Alarm.frost_shell q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C,δ,hC,hδ,?_⟩
  intro Ω _ P W φ B A m s w h j hj t ht hs
  unfold FrostPulseTest
  intro a hp z x
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  let p := a.medium h.cube z rfl hy
  have h₂ : Decay.Prepared p.U r heatCost := h.prior_prepared hj ht hr hy z
  have hw : r^2 ≤ 2*(1:ℝ) :=
    (pow_le_one₀ hr.le hs.1).trans (by norm_num)
  have he := (hf hr hs.1 hs.2 hp rfl h.cube p h₂ zero_lt_one hw x).2
  simp only [inv_one, Complex.ofReal_one, one_smul, inv_pow, ← div_eq_mul_inv] at he
  exact he

theorem FrostPulseTest.evaluate {h : s.Room w} {hj : j ≤ s.grid.k} {ht : t ∈ s.grid.arc j}
    (h₀ : h.FrostPulseTest hj ht C δ) (hd : 0 < δ)
    (hp : 0 < radiusTime t/512) (z : ℕ → Ω) (T : (ℕ → Ω) → Op)
    (hv : Reach s j (T z)) (p : Ends) :
    let a := h.contact hj ht
    let V := Shot.MotionData.charge (U:=T) a.G
    let D := 3 * (C/radiusTime t)^2 * ‖T z‖
    ‖physicalHeatSmoothedKernel hp (V z) p‖ ≤ D ∧
    (4*Real.sqrt (s.grid.t (j+1)) ≤ dist p.1 p.2 →
      0 < dist p.1 p.2 →
      ‖physicalHeatSmoothedKernel hp (V z) p‖ ≤ D *
        Real.exp (-(δ/4 * (dist p.1 p.2/Real.exp t)))) := by
  intro a V D
  let u := a.G z (physicalHeatVector hp p.1)
  let v := a.G z (physicalHeatVector hp p.2)
  obtain ⟨hx,h₁⟩ := h₀ hp z p.1
  obtain ⟨hy,h₂⟩ := h₀ hp z p.2
  have he : ‖physicalHeatSmoothedKernel hp (V z) p‖ = ‖⟪u,T z v⟫_ℂ‖ := by
    change ‖⟪physicalHeatVector hp p.1,
      (-(a.G z*T z*a.G z)) (physicalHeatVector hp p.2)⟫_ℂ‖ = _
    rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,inner_neg_right,norm_neg,← Shot.green_symm]
  rw [he]
  have hc := (norm_nonneg u).trans hx
  constructor
  · have hh := (norm_inner_le_norm (𝕜:=ℂ) u (T z v)).trans
      (mul_le_mul hx (((T z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_left hy (norm_nonneg _))) (norm_nonneg _) hc)
    exact hh.trans (by unfold D; nlinarith only [mul_nonneg (sq_nonneg (C/radiusTime t)) (norm_nonneg (T z))])
  intro hfar hpos
  let R := dist p.1 p.2/(4*Real.exp t)
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨u₁,hu₁,hu₂⟩ := h₁ R hR
  obtain ⟨v₁,hv₁,hv₂⟩ := h₂ R hR
  have hr : R*Real.exp t = dist p.1 p.2/4 := by unfold R; field_simp; ring
  have hz : ⟪(u₁:H),T z (v₁:H)⟫_ℂ = 0 := by
    rw [← inner_conj_symm,hv hv₁ hu₁ (by rw [dist_comm,hr];linarith only [hfar,hpos]), map_zero]
  have hle : Real.exp (-(δ*R)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le hR))
  refine (Shot.pivot_pair (T z) hc (mul_nonneg hc (Real.exp_pos _).le)
    (mul_le_of_le_one_right hc hle) hx hy hu₂ hv₂ hz).trans_eq ?_
  unfold D R
  ring_nf

end Room
end Gauge
end Critical.Shield.Method.Vary
end
