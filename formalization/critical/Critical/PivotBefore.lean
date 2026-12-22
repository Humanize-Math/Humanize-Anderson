import Critical.PivotPlate

/-! All radii strictly before a shot have a common cap at the
limiting parameters. This includes visits on the integer boundary. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotBeforeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}


namespace Gauge
variable (s : Gauge W φ m B A)

def BeforeShot (w : Input) (y R : ℝ) : Prop :=
  ∀ j ≤ s.grid.k, ∀ t ∈ s.grid.arc j, t < y → s.ratioAt w j t ≤ 5*R

theorem before_site (c : Covered W φ m B J R N) (hn : N ≤ A)
    (he : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ)) (h : Site W φ m B J R N L n u) :
    s.BeforeShot u (-β*L) (11/10*R) := by
  obtain ⟨v,l,hv⟩ := h.gauge
  have hl : A ≤ -u.1 := ha.trans_le (h.plate c.positive).1
  have hh : -u.1 ≤ (⌊A⌋₊:ℝ)+1 := by rw [he]; linarith only [h.range.1.1]
  have hy : -β*L ≤ -β*(-u.1) :=
    mul_le_mul_of_nonpos_left h.top (neg_nonpos.mpr q.beta.le)
  intro j hj t ht ht'
  apply (s.ratio_le u j t _).mpr
  rcases hh.eq_or_lt with h₀|h₀
  · have hs := switch_grid (g := s) c.incoming hn h₀ hv.valid hy le_rfl hv.cap
    have hu := (hs.extend (S := 11/10*R) (by linarith only [c.large])
      (by linarith only [c.large]) (by linarith only [c.large])).through
      (by linarith only [c.large])
    exact (hu j hj t ht ht'.le).trans (mul_le_mul_of_nonneg_right
      (by linarith only [c.large]) (s.rolling (-u.1) u.2.1).i.variance_pos.le)
  have hf := (Nat.floor_eq_iff (s.pos.le.trans hl)).mpr ⟨(Nat.floor_le s.pos.le).trans hl,h₀⟩
  have hs : Through (v.sample u.2.1) P t R :=
    fun i hi z hz hzt => hv.cap i hi z hz (hzt.trans ht'.le)
  have hc := (s.through v u.2.1 hl hf (ht'.trans_le hy)).mpr hs
  exact (hc j hj t ht le_rfl).trans (mul_le_mul_of_nonneg_right
    (by linarith only [c.large]) (s.rolling (-u.1) u.2.1).i.variance_pos.le)

theorem before_center (c : Covered W φ m B J R N) (hn : 0 < N)
    (he : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ)) (h : NearSite W φ m B J R N n w) :
    ∀ᶠ u in 𝓝 w, ∀ L, Site W φ m B J R N L n u → s.BeforeShot w (-β*L) (2*R) := by
  have hh : w ∈ Plate β J A := by rw [ha];exact h.plate c.positive hn
  filter_upwards [eventually_nhdsWithin_iff.mp (s.all_ratios hh)] with u hu L hs j hj t ht ht'
  have hu' : u ∈ Plate β J A := by rw [ha];exact hs.plate c.positive
  have hc := s.before_site c ((le_max_left _ _).trans_eq ha.symm) he ha hs j hj t ht ht'
  exact (hu hu' j hj t ht).trans (by linarith only [hc,c.large])

end Gauge
end Critical.Shield.Method.Vary
