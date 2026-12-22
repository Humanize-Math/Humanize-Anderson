import Critical.OriginTouchExcept

import Critical.OriginTouchItems
import Critical.OriginTouchReportAt
import Critical.OriginTouchWeights
import Critical.OriginSlopeSample

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchDirectionalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchDirectionalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
open Shot Outer RollingNoise.Six Outer.Residual.Touch
local notation "ν₁" => Seed.product P

set_option maxHeartbeats 650000 in
theorem directional_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    0 < w.2.1.2.1 → w.2.1.2.1^2*N ≤ 64 →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let g := w.2.1.2.1
    let ℓ := stretch N A θ (-w.1)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    ∀ (hQ : matrixCube (G w.2.1) (1/8)) (a b : ℝ),
      |a| ≤ 2*C*(g*ℓ^2)^2 → |b| ≤ (2+C)*(g^2)^2 →
      Report (ν₁) (r.tangentMode h σ a b)
        (Tangent.Origin.field (Seed.copy W 0) φ hQ (Real.exp (-(-w.1))) ℓ w.2.1.1 g a b)
        ((Real.exp (-(-w.1))*ℓ)^2) (root N) (g*ℓ^2) := by
  obtain ⟨d⟩ := jet_split φ
  filter_upwards [price_book W φ m hprof B J hu d hc,guard_price W φ m B J hu d,
    mask_budget W φ m hprof B J hu d,grows.eventually (eventually_ge_atTop (100000:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (1024*C)),short_exp (b:=1) zero_lt_one,
    small_radii φ] with N h₁ h₂ h₃ hx he ht₀ h₄ h₅
  intro A θ s w hw p hp hg hq h r σ j g ℓ ha hE hQ a b hm hn
  let v := h.contact r.bound r.arc
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : v.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hr : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
  have hσ : (h.data.i.ε*ℓ)^2 = v.S := by
    rw [ht,hr]
    unfold ℓ stretch
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hv : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  have hc' : h.data.c = w.2.1.1 := (values h.pos w.2.1 h.inside).1
  have hG : v.a = matrixHeat (G w.2.1) hQ := by
    change matrixHeat h.data.G h.cube = _
    congr 1
    exact (values h.pos w.2.1 h.inside).2.2
  obtain ⟨hL,hL'⟩ := Plate.limits hp s.pos.le
  have hi : Real.exp (-(A+2)) < h.data.i.ε := by
    rw [hr,Real.exp_lt_exp]
    linarith only [hL']
  have h' : Small (root N) h.data.g ℓ := by
    rw [hv]
    exact Tangent.Origin.small p hL hL' (by linarith only [hx]) he hg hq
  rw [← hv] at hm hn ⊢
  obtain ⟨hm',hn'⟩ := tame_weights h' ht₀ hm hn
  have hy : v.S ≤ 1 := ht.le.trans (pow_le_one₀ hs.le (h₅ p).1)
  have hg' : h.data.g ≤ 1 := by
    simpa only [pow_zero,mul_one,inv_one] using h'.reduce (by decide : 0+0 ≤ 30)
  have hl := zero_lt_one.trans_le h'.lower
  have hα := mul_pos h'.positive (sq_pos_of_pos hl)
  have h₀ := h₁ h p hp ha ht
  obtain ⟨hhi,hhi',hφ,hout⟩ := h₂ h p hp hE ht
  have hM := h₃ hw p hp ha hE hm' hn'
  rw [← hc',← hr,hσ]
  refine h₀.report_at φ (Seed.copy W 0) h.data.i v hQ hG hσ s.surface_coupled
    (Real.exp_pos _) hi hhi hhi' hφ hy hc hm hn' h'.positive hg' hα h'.amplitude ht₀ h'.unit
    ((r.observed h hw σ).velocity a b) ?_
  intro hX
  have hO := Receipt.rms (hout hm' hn' hX) v.positive.le hy
  rw [← ht] at hM
  have hz : Real.exp (-A) ≤ root N^(-200:ℤ) := by simpa using (h₄ p.low).le
  have hb := index_budget p h' hx (h.plate_strength hp p).1 hz
  exact ((hO.less hM v.positive.le).weaken hb).same (r.stalk h d hw hg hi ht a b).symm
end Gauge
end Critical.Shield.Method.Vary
