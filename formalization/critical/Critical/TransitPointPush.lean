import Critical.TransitPointCrude

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointPushInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


/-- Mask velocity in a physical direction corrected by one earlier noise motion. -/
def signal (h : s.Room w) (v : Input) (U : ℕ → (ℕ → Ω) → UnitTorusOperator)
    (l : ℕ) (z : ℕ → Ω) :=
  h.maskRate l z v (h.jet v s.surface l z + U l z)

/-- The mask velocity caused by the noise motion alone. -/
def effect (h : s.Room w) (v : Input) (U : ℕ → (ℕ → Ω) → UnitTorusOperator)
    (l : ℕ) (z : ℕ → Ω) :=
  signal h v U l z - h.maskRate l z v (h.jet v s.surface l z)

/-- After the last perturbed annulus there is no further noise input.
Only propagation of the existing velocity through the masks remains. -/
def Propagates (h : s.Room w) (v : Input) (U : ℕ → (ℕ → Ω) → UnitTorusOperator)
    (i j : ℕ) : Prop :=
  ∀ l ∈ Finset.Ico i j, ∀ᵐ z ∂((ν₀).restrict (h.safe j)),
    U (l+1) z = U l z + s.update l (effect h v U l z)

variable {v : Input} {U : ℕ → (ℕ → Ω) → UnitTorusOperator}

theorem Propagates.moved_eq {i j : ℕ} (e : Propagates h v U i j) (hi : i ≤ j) :
    U j =ᵐ[(ν₀).restrict (h.safe j)] moved (s := s) i j (U i) (effect h v U) := by
  have ht := ae_all_iff.mpr (fun l : ℕ => ae_all_iff.mpr (e l))
  filter_upwards [ht] with z hz
  unfold moved
  calc
    U j z = U i z + ∑ l ∈ Finset.Ico i j, (U (l+1) z - U l z) := by
      rw [Finset.sum_Ico_sub (fun l => U l z) hi]
      abel
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hz l hl,add_sub_cancel_left]

/-- At later observations the unsmoothed price of the full physical velocity
is automatic. Only the earlier smoothed price and local mask responses enter. -/
theorem points_push {H X : ℝ} (ha : s.Account X) (ht : Threshold q (crude m H) A)
    (hx : -A/100 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hm : AEStronglyMeasurable (U j₀) ν) (hu : AEStronglyMeasurable (U i₀) ν₀)
    (he : Propagates h v U i₀ j₀)
    (hc : Cost ν₀ (fun z => ‖U i₀ z‖^2) (Real.exp (H*A)))
    (hk : Cost ν (fun z => energy (backtime_pos s x)
      (r.terminal h v (r.shiftedJet h v (U i₀)) z)) (prior A/(b₀).S^3))
    (hs : ∀ l ∈ Finset.Ico i₀ j₀, Cost ν (fun z => ‖signal h v U l z‖^2) (prior A)) :
    p.Points h v (U j₀) (Real.exp (-A/8)) := by
  have hi := p.face_le hxy
  refine p.points_after r h ht hx hxy hy hw hm (hu.mono_measure Measure.restrict_le_self)
    (Propagates.moved_eq h he hi) hk (r.earlier_crude h ha hw hx (hxy.trans hy) hi hv hu hc) ?_
  simpa only [amplitudeAt,effect,add_sub_cancel] using hs

end Gauge.Shot
end Critical.Shield.Method.Vary
