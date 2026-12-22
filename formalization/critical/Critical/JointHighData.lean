import Critical.JointHighGaussian

/-! Uniform inputs to the block expansion at the actual mesoscopic
cutoff. The mass of the covariance stays in a fixed compact interval
by the second-order estimate on an earlier arc. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Alarm.Mass.Force

def fine (b : Look Ω m) := fineTime b.a b.x
def Late (b : Look Ω m) := b.a.r.logPoint 0 ≤ b.fine
def field (b : Look Ω m) := courseField b.a b.index b.fine

theorem Valid.fine_arc (h : b.Valid W φ L B J rates e K)
    (hn : 2 ≤ b.N) (hl : b.Late) :
    b.index < b.j ∧ b.fine ∈ b.a.r.arc b.index := by
  obtain ⟨c,hc⟩ := h.cut hn
  rw [← hc]
  cases c with
  | initial ht => exact (not_lt.mpr hl ht).elim
  | mesh i hi h₁ h₂ => exact ⟨hi,h₁,h₂.le⟩

theorem Valid.field_bound (h : b.Valid W φ L B J rates e K)
    (hn : 2 ≤ b.N) (hl : b.Late) :
    ∃ U : ℝ, ∀ z, ‖b.field z‖ ≤ U := by
  obtain ⟨hj,hx⟩ := h.fine_arc hn hl
  have hh := hj.trans_le h.level
  obtain ⟨p,hp⟩ := h.record.frozen hh hx
  let M := q.setup.potential/micro (L+1) B b.a.i
  have hu : ∀ z, ‖(b.a.pre b.index).V z‖ ≤ M := h.record.origin.bounded _ hh.le
  have hm : 0 ≤ M := div_nonneg q.setup.bound
    (micro_pos h.record.origin.start.hl h.record.origin.start.hb b.a.i).le
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have ht := Mass.pos b.fine
  refine ⟨M+M*(radiusTime b.fine/(10*q.setup.δ))*M,?_⟩
  intro z
  rw [field,hp]
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hu z)
    ((norm_mul_le _ _).trans ?_))
  exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (hu z) ((p z).inverse_bound hd)
    (norm_nonneg _) hm)) (hu z) (norm_nonneg _) (mul_nonneg hm (div_nonneg ht.le hd.le))

def mass (P : ProbabilityMeasure Ω) (b : Look Ω m) :=
  b.N * ProbabilityTheory.variance (Kernel.constant b.field) (supply P)

structure Ready (P : ProbabilityMeasure Ω) (b : Look Ω m) (rates : Contact.Rates)
    (C H : ℝ) : Prop where
  length : 2 ≤ b.N
  late : b.Late
  kernel : Nonempty (Kernel (supply P) b.field (peeling b.fine))
  patches : CutBounds b.a P b.index b.fine C H (peeling b.fine)
  compact : mass P b ∈ Icc 0 (budget rates)

theorem ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ᶠ N in atTop,
    ∀ {b : Look Ω m}, b.N = N → b.Valid W φ L B J rates e K → b.Late → Ready P b rates C H := by
  obtain ⟨C,H,hC,hH,hh⟩ := cut_bounds W φ m L B J
  obtain ⟨A,d,hA,hd,hk⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  refine ⟨C,H,hC,hH,?_⟩
  filter_upwards [hh,hk,eventually_ge_atTop (2:ℝ)] with N hu hb hn
  intro b he h hl
  subst N
  obtain ⟨hj,hx⟩ := h.fine_arc hn hl
  have hi := hj.trans_le h.level
  have hp : priorSafe b.a P b.index := fun i hu => h.safe i (hu.trans hj)
  obtain ⟨_,hv,hv'⟩ := hb rfl h.record hi.le hx
  have hk := hv' (peeling b.fine) (by unfold radiusTime; ring)
  obtain ⟨k⟩ := h.record.kernel hm hi hx hv hA hd hk
  refine ⟨hn,hl,⟨k⟩,hu rfl h.record hi hp hx,?_,?_⟩
  · exact mul_nonneg b.a.i.length_pos.le (variance_nonneg _ _)
  · have hm := (h.past.orders b.index hj b.fine hx).variance h.record k
    exact (mul_comm _ _).trans_le (((le_div_iff₀ b.a.i.length_pos).mp hm).trans (le_max_right _ _))

end PointCut.Look
end Critical.Shield.Method
