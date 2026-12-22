import PaperAlignment.ShapeAlarmPrefix
import PaperAlignment.ShapeCellPrior
import PaperAlignment.ShapeCellPulse
import Critical.TangentFlowPulseLower

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
open Critical.TwoLoop.Return.FinitePart (segment)
local instance solvePulsePrice : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {κ : ℝ} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source

open Scan Force
variable {i : ℕ}

theorem segment_pulse_lower {α : ℝ} (hα : 0 < α) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m},
      a.Origin W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) L B → a.i.length = n → ∀ i < a.r.k, priorSafe a P (i+1) →
      ∀ k, LowerSlot (supply P) (pulseField a i) (Real.exp (a.r.logPoint (i+1))) n C α k := by
  obtain ⟨_,_,_,_,hp⟩ := segment_post_supply W φ ψ m L B hm
  obtain ⟨_,_,hi⟩ := incoming_slots q
  obtain ⟨C,hC,h⟩ := jump_below q hα
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,hi,h] with n hp' hi' h'
  intro tₛ htₛ a ho ha i hj hs k
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,i,hj,(a.r.tiles i).label 0,fun j h => (hs j (h.trans (Nat.lt_succ_self _))).safe⟩
  have he : a.r.logPoint (i+1) = Source.decision b := by
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  obtain ⟨⟨p⟩,_⟩ := hp' htₛ ho ha i hj (decision_time b)
  have he' : pulseField a i = deltaField b := by
    unfold pulseField
    rw [he,show courseField a i (Source.decision b) = incoming b from
      track_field (full b) ho (le_refl i) (at_decision b)]
    rfl
  rw [he,he']
  intro t ht
  exact h' (v := b) ho ha (hs i (Nat.lt_succ_self i)).safe (hi' (v := b) ho ha).2 p k ht

end PointCut
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
open Critical.TwoLoop.Return.FinitePart (segment)
local instance solvePulseStep : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {κ : ℝ} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar

variable {i : ℕ} {u t l A D K : ℝ}

theorem segment_narrow_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hmv : MovingProbes m) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → ∀ {i}, i < a.r.k → priorSafe a P i →
      ∀ {u t}, t ∈ a.r.arc i → HalfSpan u t →
        Real.exp t ≤ 1 ∧ 2*Real.pi*Real.exp t ≤ 1 ∧
        ∀ p, Arc.Entries (supply P) p (peeling u) (Real.exp u) (courseField a i t) D := by
  obtain ⟨C,γ,hc,hγ,h⟩ := Arc.fixed_range (b := 1/16) q (show (0:ℝ) < 1/32 by norm_num)
  have := Source.loss_nonneg γ
  refine ⟨1+2^16*(C*Source.loss γ),by positivity,?_⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  filter_upwards [eventually_ge_atTop (2*N₀)] with N hn
  intro tₛ htₛ a ha ho i hi hs u t ht hw
  subst N
  let b := full (visit hi hs)
  have hr' := on_track hi hs ht
  have hu := exp_le a ht
  have hπ : 2*Real.pi*Real.exp t ≤ 1 := by
    have hn' : N₀ ≤ a.N := by linarith only [hn,ho.origin.high]
    exact (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (b.interval hr').2)
      (by positivity : 0 ≤ 2*Real.pi)).trans ((hN₀ a.N hn' a.i ho.origin.start.low).patch a.r _ hi)
  refine ⟨hu,hπ,fun p => ?_⟩
  have hm := (ho.control_stationary hmv hi.le ht).1.meas
  rw [on_field ho.origin hi hs ht] at hm ⊢
  obtain ⟨hr,hρ⟩ := hw.pair
  have hf := pow_le_pow_left₀ (Real.exp_pos u).le hr 2
  have hl := hw.2
  have h₃ : 4*(radiusTime u/16) ≤ 1 := by
    unfold radiusTime
    linarith only [hf,pow_le_one₀ (Real.exp_pos _).le hu (n:=2)]
  have he := h b ho.origin (le_refl i) hr' hu hπ (peeling u)
    (by unfold radiusTime at hl ⊢; linarith only [hl])
    (by unfold radiusTime; linarith only [hf]) h₃
  exact Arc.uniform_range (Real.exp_pos _) hγ hc hr hρ hm he

end PointCut
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
open Critical.TwoLoop.Return.FinitePart (segment)
local instance solvePulsePrefix : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {κ : ℝ}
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


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}

theorem segment_prefix_entries (hc : SegmentPeelControl W φ ψ q m 2 B J κ rates e) (hz : e.z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℝ in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = M → ∀ {j : ℕ}, j < a.r.k →
      (AdmissibleRecord W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m 2 B J a ∧ priorSafe a P j ∧
          withinCap a P (κ*(coupling a.i.strength a.i.ε)^2) (j+1)) →
      ∀ {y : ℝ}, y ∈ a.r.arc j → PointCut.Entry (supply P) (courseField a j y) y M C := by
  obtain ⟨K,C,hK,hC,hh⟩ := PointCut.segment_prior_entries W φ ψ m 2 B J e hz
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,hc K hK,(tendsto_roughThreshold_atTop_zero e.f 4).eventually
    (ge_mem_nhds e.top)] with M h₁ h₂ h₃ tₛ htₛ a ha j hj ho y hy
  obtain ⟨he,hp,hb⟩ := ho
  have h₄ := (h₂ htₛ a ha he j hj.le y hy
    ⟨fun i hi => hb i (by omega),fun t ht _ => hb j (by omega) t ht,
      (hb j (by omega) y hy).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩ hp).2
  exact h₁ htₛ ha he h₃ hj hp hy le_rfl h₄

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
open Critical.TwoLoop.Return.FinitePart (segment)
local instance solvePulseLower : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {κ : ℝ} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar

variable {i : ℕ} {u t l A D K : ℝ}

def SegmentBefore (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J κ : ℝ)
    (a : Course (Space Ω) m) (j : ℕ) :=
  AdmissibleRecord W φ q m 2 B J a ∧ priorSafe a P j ∧
    withinCap a P (κ * (coupling a.i.strength a.i.ε)^2) j

theorem segment_narrow_entries (hc : SegmentPeelControl W φ ψ q m 2 B J κ rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = M →
    ∀ {j : ℕ}, j < a.r.k → SegmentBefore W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B J κ a j →
      ∀ {t u : ℝ}, t ∈ a.r.arc j → HalfSpan u t → a.r.logPoint 0 ≤ u →
      radiusTime t = 2*radiusTime u → narrow a P u j t C := by
  obtain ⟨A,hA,h₁⟩ := Vary.Gauge.Room.segment_prefix_entries hc hz
  obtain ⟨D,hD,h₂⟩ := segment_narrow_uniform W φ ψ m 2 B J hmv
  obtain ⟨F,hF,h₃⟩ := segment_pulse_lower (show (0:ℝ) < 1/32 by norm_num) W φ ψ m (2+1) B hm
  obtain ⟨K,hK,hl⟩ := Arc.lateral
  obtain ⟨n,h₀⟩ := half_count q
  let c := narrowCost K F D A
  have hp (k) : 0 < c k := narrowCost_pos hK hF hD hA k
  let C := ∑ k ∈ Finset.range (n+1), c k
  have hb (k : ℕ) (hk : k ≤ n) : c k ≤ C :=
    Finset.single_le_sum (f:=c) (fun d _ => (hp d).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨C,(hp 0).trans_le (hb 0 (Nat.zero_le _)),?_⟩
  filter_upwards [h₁,h₂,h₃,eventually_ge_atTop (1:ℝ)] with M h₁' h₂' h₃' hn
  intro tₛ htₛ a ha j hj h t u ht htu hs htime
  subst M
  obtain ⟨hi,hu,hd⟩ := h₀ a.r hs htu hj ht
  obtain ⟨ho,hsafe,hcap⟩ := h
  have hprev {k} (hk : k ≤ j) : priorSafe a P k := fun l hlo =>
    hsafe l (hlo.trans_le hk)
  have hi' := earlier_face a.r hj ht hs htu.1 htime
  have he : AdmissibleRecord W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m 2 B J a ∧ priorSafe a P (a.r.firstFace u) ∧
      withinCap a P (κ*(coupling a.i.strength a.i.ε)^2) (a.r.firstFace u+1) :=
    ⟨ho,hprev hi,fun k hk => hcap k (hk.trans_le hi')⟩
  have hv : narrow a P u (a.r.firstFace u) u A := h₁' htₛ rfl (hi.trans_lt hj) he hu
  have hz' := narrow_climb hK hF hD hA hl ho hmv hj hsafe hi hu ht htu hn hv
    (fun {_} hk => h₂' htₛ rfl ho (hk.trans_lt hj) (hprev hk))
    (fun {k} hk => h₃' htₛ ho.origin rfl k (hk.trans hj) (hprev hk) 8)
  exact Arc.Rates.mono hz' (Real.exp_pos _) hn (hp _).le (hb _ hd)

end PointCut
end Critical.Shield.Method
end
