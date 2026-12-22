import Critical.TransitWideControl

/-! The two extended observations use the same moment of the final
response. Narrower tests follow by restricting the range of lengths. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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




def BothDirections (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C α V : ℝ) (n : ℕ)
    (w : Input) (v : State) : Prop :=
  EndDirections W φ m B J R N C α n w v ∧ WideDirections W φ m.half B J R N V n w v ∧
    WideDirections W φ m.half.half B J R N V n w v

namespace Shooting
local notation "k₀" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0

/-- Only the annular transport of the physical inverse remains at this
terminal point. The size of its tangent is supplied by the iteration. -/
def WideRequirement {P : s.Shot (-Critical.Budget.a*A)} {H : s.Room w}
    (b : Gauge.EndBlock P H (r₀)) (n : ℕ) (J R C d : ℝ)
    (x : Tangent.Match.Velocity MatrixData) (D : ℝ) : Prop :=
  let g := w.2.1.2.1
  let v := reverseVelocity (r₀) g x
  |2*g*v.2.1 - d*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) →
  ‖kinetic v‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) →
  ‖direction v‖ ≤ Real.exp (8*A) → s.TailMean w v N R D ∧ s.TailHeat w v N R D ∧
  (NearSite W φ m.half B J R A n w → ∀ g : Gauge W φ m.half B A,
    (∀ᶠ u in 𝓝 w, g.Room u) → g.TailMean w v A R D) ∧
  (NearSite W φ m.half.half B J R A n w → ∀ g : Gauge W φ m.half.half B A,
    (∀ᶠ u in 𝓝 w, g.Room u) → g.TailMean w v A R D) ∧ P.FixedTransport H (b.U x)

variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
  (he : |d| ≤ C)
  (hf : Matched (T.m 0) (T.b 0) C d N w.2.1.2.1 a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)

include he hf hi ht in
theorem wide_block {α V : ℝ} (hc : Gauge.EndControl W φ m B J R N C α)
    (hs₁ : WideControl W φ m.half B J R N C V)
    (hs₂ : WideControl W φ m.half.half B J R N C V)
    (hs : ActiveCenter W φ m B J R N n w) (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (ρ : State)
    (hh : T.matrix (k₀) (Tangent.Match.trial a b w.2.1.2.1 (1,ρ)) = 0)
    {P : s.Shot (-Critical.Budget.a*A)} (d₀ : Gauge.EndBlock P hw.self_of_nhds (r₀))
    (e : Gauge.Bounds) (heq : T.D = (d₀.close (k₀) e).D)
    (hb : WideRequirement d₀ n J R C d (Tangent.Match.trial a b w.2.1.2.1 (1,ρ))
      (T.D (k₀) (Tangent.Match.trial a b w.2.1.2.1 (1,ρ)))) :
    FinalBounds s w n J R N C θ d w.2.1.2.1 (BothDirections W φ m B J R N C α V)
      (Tangent.Match.trial a b w.2.1.2.1 (1,ρ)) (T.D (k₀) (Tangent.Match.trial a b w.2.1.2.1 (1,ρ))) := by
  intro hv hk hd
  obtain ⟨hm,hk',hp,hp',hf'⟩ := hb hv hk hd
  have hhit := (resolved_finish h p hg hq he hf hi ht ρ).mpr hh
  have h₁ := hs₁ _ ρ hhit (w:=w) hs.1 ha
    (fun hs g hroom => wide_probe h p hg hq he hf hi ht ρ (hp hs g hroom))
  have h₂ := hs₂ _ ρ hhit (w:=w) hs.1 ha
    (fun hs g hroom => wide_probe h p hg hq he hf hi ht ρ (hp' hs g hroom))
  rw [resolved_same] at h₁ h₂
  refine ⟨hm,hk',?_,?_⟩
  · intro hm' g hg' L hL
    have hN := (le_max_left N (n:ℝ)).trans_eq ha.symm
    exact hp (by rw [ha];exact hm'.wide) g hg' L
      ⟨hL.1,hL.2.trans (mul_le_mul_of_nonneg_left hN (by norm_num))⟩
  refine Filter.Eventually.and ?_ (h₁.and h₂)
  refine hc (k:=k₀) (e:=e) (X:=Tangent.Match.trial a b w.2.1.2.1 (1,ρ))
    hw d₀ hs hn ha rfl hd hf' ?_
  have hy : -Critical.Budget.a*A ≤ 0 := by
    unfold Critical.Budget.a
    linarith only [s.pos]
  have hh' := (resolved h p hg hq he hf hi ht).read_bound ρ hhit
    (resolved_read h p hg hq he hf hi ht hy zero_le_one
      (Real.one_le_exp_iff.mpr (by linarith only [s.pos])))
  rw [neg_mul,sub_neg_eq_add,one_mul] at hh'
  rw [← heq]
  exact hh'

end Shooting
end Critical.Shield.Method.Vary
