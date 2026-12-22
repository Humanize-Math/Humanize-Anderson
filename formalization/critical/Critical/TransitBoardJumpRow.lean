import Critical.TransitBoardJumpAverage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jumpRowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open LinearFlow
variable {ℓ : ℕ}

namespace DeckFace

variable (p : g.DeckFace y ℓ) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe ℓ
local notation "k₀" => ℓ
open Shot (sandwich sandwich_shift sandwich_pairing finite_sandwich)
open Tangent Tangent.Match

def tangentMap (z : ℕ → Ω) : Input →ₗ[ℝ] UnitTorusOperator where
  toFun v := sandwich (c₀) z v.2.1 (h.tangentJet (k₀) z v)
  map_add' u v := by
    have hh := sandwich_shift (c₀) z u.2.1 v.2.1 1
      (h.tangentJet (k₀) z u) (h.tangentJet (k₀) z v)
    simp only [one_smul] at hh
    rw [map_add]
    exact hh
  map_smul' t v := by
    let D := h.tangentJet (k₀) z v
    have hh := sandwich_shift (c₀) z (0:State) v.2.1 t 0 D
    have hz := sandwich_shift (c₀) z (0:State) 0 1 0 0
    simp only [one_smul,add_zero] at hz
    have h₀ := add_left_cancel ((add_zero (sandwich (c₀) z 0 0)).trans hz)
    rw [zero_add,zero_add,← h₀,zero_add] at hh
    rw [map_smul]
    exact hh

theorem tangentMap_eq (hw : ∀ᶠ u in 𝓝 w, g.Room u) (v : Input) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe (k₀)), p.tangentMap h z v =
      sandwich (c₀) z v.2.1 (h.jet v g.surface (k₀) z) := by
  filter_upwards [h.tangentJet_eq hw p.bound v] with z hz
  exact congrArg (sandwich (c₀) z v.2.1) hz


theorem finite_tangent (hw : ∀ᶠ u in 𝓝 w, g.Room u) (v : Input) :
    IntegrableOn (fun z => p.tangentMap h z v) (h.safe (k₀)) ν₀ := by
  have hb : StronglyMeasurable (c₀).b.V := by
    have hh := g.potential_meas (ℓ) w
    rw [funext (h.potential (ℓ))] at hh
    exact hh
  exact finite_sandwich (c₀) hb (fun z => h.bounded p.bound (restore W z))
    (h.finite_jet hw p.bound v) v.2.1


def signedMode (v : Input) (k : Grid 4) :=
  ∫ z in h.safe (ℓ), p.actualMode h v k z ∂ν₀
def modeFactor (k : Grid 4) :=
  (Meter.refSum (radiusTime y) (kinetic w.2.1) k)^2 * (c₀).base^2

theorem speed_eq (v : Input) (D : (ℕ → Ω) → UnitTorusOperator) (k : Grid 4) (z : ℕ → Ω) :
    p.speedMode h v D k z = p.modeFactor h k * obs k (sandwich (c₀) z v.2.1 (D z)) := by
  let e := torusOperatorMode 1 k
  change _ = _ * (⟪e,sandwich (c₀) z v.2.1 (D z) e⟫_ℂ).re
  rw [← inner_conj_symm,Complex.conj_re,sandwich_pairing,modeFactor,mul_assoc,
    mul_div_cancel₀ _ (sq_pos_of_pos (c₀).base_pos).ne',mul_neg,← neg_mul]
  rfl

variable (hw : ∀ᶠ u in 𝓝 w, g.Room u)

def modeRow (k : Grid 4) (z : ℕ → Ω) : Input →ₗ[ℝ] ℝ :=
  p.modeFactor h k • ((obs k).toLinearMap.comp (p.tangentMap h z))

include hw in
theorem modeRow_eq (v : Input) (k : Grid 4) :
    ∀ᵐ z ∂(ν₀).restrict (E₀), p.modeRow h k z v = p.actualMode h v k z := by
  filter_upwards [p.tangentMap_eq h hw v] with z hz
  change p.modeFactor h k * obs k (p.tangentMap h z v) = _
  rw [hz,actualMode,speed_eq]

include hw in
theorem modeRow_integrable (v : Input) (k : Grid 4) :
    Integrable (fun z => p.modeRow h k z v) ((ν₀).restrict (E₀)) :=
  ((obs k).integrable_comp (p.finite_tangent h hw v)).const_mul (p.modeFactor h k)

def physicalRow (k : Grid 4) : Input →ₗ[ℝ] ℝ where
  toFun v := ∫ z in (E₀), p.modeRow h k z v ∂ν₀
  map_add' u v := by
    simp only [map_add]
    exact integral_add (p.modeRow_integrable h hw u k) (p.modeRow_integrable h hw v k)
  map_smul' c v := by simp only [map_smul,RingHom.id_apply,integral_smul]

theorem physicalRow_eq (v : Input) (k : Grid 4) :
    p.physicalRow h hw k v = p.signedMode h v k :=
  integral_congr_ae (p.modeRow_eq h hw v k)

variable {v : Input} {k : Grid 4} {X : ℝ}

theorem scale_secant (k : Grid 4) (v : Input) (c u : ℝ) (z : ℕ → Ω) :
    p.modeSecant h (c • v) k u z = c*p.modeSecant h v k (c*u) z := by
  by_cases hc : c = 0
  · subst c
    simp [modeSecant,fixedMode,← p.mode_read h]
  have he : p.fixedMode h (c • v) k u = p.fixedMode h v k (c*u) := by
    funext a
    simp only [fixedMode,Prod.smul_snd,Prod.smul_fst,map_smul,smul_smul,mul_comm u c]
  rw [modeSecant,he,modeSecant,smul_smul,mul_comm u c]
  rw [mul_comm c u,← div_div,mul_div_cancel₀ _ hc]

theorem relative_secant (p : g.DeckFace (-N/100) ℓ) (b : g.ModeScale X N) (ha : N ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, g.Room u) (v : Input) (hk : lowProbe k)
    (hr : (ν₀).real (h.safe (ℓ))ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      |(∫ z, p.modeSecant h v k u z ∂ν₀) - p.physicalRow h hw k v| ≤
        (4*Real.exp (-(9*A))) * ‖v‖ := by
  by_cases hv : v = 0
  · subst v
    filter_upwards with u
    have hc (z : ℕ → Ω) : p.modeSecant h 0 k u z = 0 := by
      simpa only [zero_smul,zero_mul] using p.scale_secant h k (0:Input) 0 u z
    simp [hc]
  let c := Real.exp (-(8*A))*‖v‖
  let d := c⁻¹ • v
  have hc : 0 < c := mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hv)
  have he : c • d = v := smul_inv_smul₀ hc.ne' _
  have hd : ‖d‖ ≤ Real.exp (8*A) := by
    rw [show d = c⁻¹ • v from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_le_iff₀ hc]
    rw [show c = Real.exp (-(8*A))*‖v‖ from rfl,mul_right_comm,Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_pos _).ne',one_mul]
  have ha' := p.scaled_mode_average h b ha hw hd hk (F:=fun _ => 1) measurable_const
    (fun z => (abs_one (α:=ℝ)).le.trans (one_le_pow₀ b.account.one)) hr
  simp only [one_mul] at ha'
  have ht : Tendsto (fun u : ℝ => c*u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul c
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_pos hc hu
  filter_upwards [ht.eventually ha'] with u hu
  have hp := mul_le_mul_of_nonneg_left hu hc.le
  conv_lhs => rw [← he]
  simp_rw [p.scale_secant h,integral_const_mul,map_smul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos hc,p.physicalRow_eq]
  refine hp.trans_eq ?_
  unfold c
  rw [show -(9*A) = -(8*A)+ -A by ring,Real.exp_add]
  ring

end DeckFace
end Gauge
end Critical.Shield.Method.Vary
