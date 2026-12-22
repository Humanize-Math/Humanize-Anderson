import Critical.TransitArcMargin
import Critical.TransitWideRules

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripVisitArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

namespace Visit
variable (h : Visit W φ m B J V N M L n a b w)
include h

theorem state_box : w ∈ Trajectory.stateBox n := by
  obtain ⟨ht,hp,hm⟩ := h.slot.box h.time
  obtain ⟨_,ha,hb⟩ := h.slot.box (left_mem_Icc.mpr h.strict.le)
  exact ⟨ht,h.current.safe.toInside.size hp hm,h.anchor.safe.toInside.size ha hb⟩

theorem open_range (hi : w.1 ∈ Ioo a b) :
    max M (n:ℝ) < -w.1 ∧ -w.1 < (n:ℝ)+1 ∧ -w.1 < L := by
  obtain ⟨hl,hu⟩ := h.slot.strip
  exact ⟨max_lt (by linarith only [hi.2,h.right]) (by linarith only [hi.2,hu]),
    by linarith only [hl,hi.1],by linarith only [hi.1,h.left]⟩

theorem site (hi : w.1 ∈ Ioo a b) (hv : 0 ≤ V) (hb : 2*d.s.β ≤ 1)
    (g : Gauge W φ m B (-w.1)) (g' : Gauge W φ m.half B (-w.1)) :
    Site W φ m B J V M L n w := by
  obtain ⟨h₁,_,h₂⟩ := h.open_range hi
  have hm := (le_max_left _ _).trans_lt h₁
  obtain ⟨i,hd⟩ := h.current.check hv hb h₂
    (by linarith only [h.short,hm]) g g'
  exact ⟨h.state_box,hm.le,h₂.le,h.short,h.close,g,i,hd⟩

theorem floor (hi : w.1 ∈ Ioo a b) : ⌊max M (n:ℝ)⌋₊ = n := by
  obtain ⟨h₁,h₂,_⟩ := h.open_range hi
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans (le_max_right M (n:ℝ)))).mpr
    ⟨le_max_right _ _,h₁.trans h₂⟩

theorem permitted (hi : w.1 ∈ Ioo a b) (hv : 0 ≤ V) (hb : 2*d.s.β ≤ 1)
    (g : Gauge W φ m B (-w.1)) (g' : Gauge W φ m.half B (-w.1))
    {c : ℝ} {a₀ : State} (ha : a₀ ∈ Gauge.Allowed W φ m B J V M c n w)
    (g₀ : Gauge W φ m B (max M (n:ℝ))) (hw : ∀ᶠ u in 𝓝 w, g₀.Room u)
    (p : g₀.Shot (-M/100)) (hw' : g₀.Room w) :
    ‖direction a₀‖ ≤ Real.exp (8*max M (n:ℝ)) ∧
    p.Physical hw' (direction a₀) (Real.exp (-(2*c*M))) := by
  obtain ⟨h₁,h₂,_⟩ := h.open_range hi
  exact ha g₀ (h.floor hi) (le_max_left _ _) h₁ h₂ (h.site hi hv hb g g') hw p hw'

end Visit
end Batch
end Critical.Shield.Method.Vary
