import Critical.AnnulusPowerUniform
import Critical.SpatialTotalPlaced

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance powerSixteenWatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

variable {θ : ℝ}

theorem power16_compare {u : ℝ} (ha : 2 ≤ A) (hl : A ≤ u) (he : ⌊u⌋₊ = ⌊A⌋₊)
    (hη : 0 < η) : u^(η/2) ≤ A^η := by
  have hp : 0 ≤ A := by linarith
  have hu := Nat.lt_floor_add_one u
  rw [he] at hu
  have h : u ≤ A^2 := by nlinarith only [hu,Nat.floor_le hp,ha]
  refine (Real.rpow_le_rpow (hp.trans hl) h (half_pos hη).le).trans_eq ?_
  rw [← Real.rpow_natCast_mul hp]
  norm_num
  ring_nf

theorem watch16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hb : 0 < B) {b : ℝ} (hb' : 0 < b)
    (K : ℝ) (hθ : 0 ≤ θ) :
    let L := (4*(θ+56)+4)/(frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb' K).choose_spec.choose
    ∀ {m : Method q.setup}, L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth}, Surface16 ζ₀ W φ m B → Clipping W φ (64*ζ₀.val) B →
      TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β → β ≤ 1/100000000 →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η →
        ∀ᶠ A in atTop,
          ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
          ∀ (_v : Gauge W φ m B (-w.1)) {k : ℕ} (hk : k ≤ s.grid.k), A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
          s.grid.logPoint k < -β*(-w.1) → Trajectory.Body.Safe β J (-w.1) w.2.1 →
          h.AgreesAt k →
          Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(6*ζ₀.val)*A) ∧
            ∀ z ∉ E, ∀ j, ∀ hj : j < k, h.Observed16 (hj.trans_le hk) z (A^η) := by
  intro L m hm hp hf ζ₀ hsix hc hT hh hδ hu
  obtain ⟨K',hK,hm',hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K' < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hsc,hpeel,hin⟩ := (hsix.and ((uniform_closed W φ m 2 (by norm_num) hf hb hT).and
    (all_inward W φ m 2 (by norm_num) hf hh hb hδ hu hT))).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  intro η hη
  obtain ⟨e,he,_⟩ := hpeel J
  have hα : 0 ≤ 64*ζ₀.val := by have := Spatial.Deep.depth_pos ζ₀; positivity
  obtain ⟨_,_,hp'⟩ := he.stopped_tests (by norm_num) hb hf hα hc hT hh hK hk' hm'
  obtain ⟨M,hd⟩ := eventually_atTop.mp (hJ.and hp')
  obtain ⟨_,hU,hu⟩ := given_probes W φ q B hb' K hθ hm hp hf
  filter_upwards [hu,prefix16 (hsc J) (half_pos hη) hU,
    eventually_ge_atTop M,eventually_ge_atTop (4:ℝ)] with A hu' hpan ha' h₃ s w h
  intro v k hk hl he hw hx hy hr
  obtain ⟨hi,hp⟩ := hd _ (ha'.trans hl)
  have hlen := v.at_length w.2.1
  have hv := v.valid hx
  have hh := (s.through v w.2.1 hl he hw).mp hr
  obtain ⟨hk',hv'⟩ := aligned_endpoint v hl he hk hw
  obtain ⟨_,h₂⟩ := hp hlen hv (hi _ hlen hv) hh hk' hv'.le
  obtain ⟨E,hE,hp',ha'⟩ := hpan h hk hl (fun _ hj => hu' h hj)
    (fun j hj => h.agreed_at v hl he (hj.trans_le hk)
      ((s.grid.logPoint_mono hj).trans_lt hw) (hy j hj) (h₂ j hj))
  refine ⟨E,hE,hp',?_⟩
  intro z hz j hj x i
  exact (ha' z hz j hj x i).mono (mul_le_mul_of_nonneg_right
    (power16_compare (by linarith) hl he hη) (by positivity))

end Room
end Gauge
end Critical.Shield.Method.Vary
