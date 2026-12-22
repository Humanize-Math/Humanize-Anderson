import Critical.CapGrowth
import Critical.Uniqueness
import Critical.Metric
import Critical.StripLifts
import Critical.Construction
import Critical.Links
import Critical.InitialScreen

/-! Selection and continuation at the same physical masses. The terminal
vertex of every path is the original unmodified inverse. All intervening
vertices are the same coarse laws used by the comparison of two paths.
The endpoint index tends to infinity, including in the escape argument. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] fourier_separable
set_option maxHeartbeats 800000
abbrev Laws := ScaledLP Fourier
def lawHomeo : Laws ≃ₜ Law := ScaledLP.homeo

theorem RealAxis.Mesh.distance {x y : Laws} {B : ℝ}
    (h : RealAxis.Mesh (lawHomeo x) (lawHomeo y) B) : dist x y ≤ B := by
  have hh : dist (lawHomeo.symm (lawHomeo x)) (lawHomeo.symm (lawHomeo y)) ≤ B := h.bound
  simpa only [Homeomorph.symm_apply_apply] using hh

namespace Trajectory
open Shooting Paths

/-- F is the clipped entry at the right endpoint of each successive
strip, starting at the physical cutoff. The midpoint is only an
auxiliary shooting mass. -/
structure Plan where
  B : ℝ
  F : ℕ → ℝ → ℝ
  I : Interval
  k : ℕ

namespace Plan
variable (p : Plan)
def base := baseMass p.B p.F p.I p.k
def Safe (x : ℝ) := x ∈ points p.I ∧ ∀ i ≤ p.k, |p.F i x| ≤ p.B

structure Conditions : Prop where
  pos : 0 < p.B
  ordered : p.I.1 ≤ p.I.2
  first : Cap.Prefixes p.B (p.F 0) (points p.I)
  left : Cap.Face p.B 1 (p.F 0 p.I.1)
  right : Cap.Face p.B (-1) (p.F 0 p.I.2)
  next : ∀ n < p.k, ∀ J, Admissible p.B p.F p.I n J →
    Cap.Prefixes p.B (p.F (n+1)) (points J) ∧
    ∀ z ∈ points J, |p.F n z| = p.B → Cap.Bridge p.B (p.F n z) (p.F (n+1) z)

theorem safe (h : p.Conditions) : p.Safe p.base :=
  Cap.midpoint h.pos h.ordered h.first h.left h.right h.next

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} (b : MassBox φ)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)

/-- Radial evolution of the actual initial mean up to the end or the first
exit. Its sign at a face is proved separately by microscopic expansion. -/
def FirstRun (x : ℝ) : Prop :=
  ∃ y A J R : ℝ, Cap.Run A J (b.value W i x) y R ∧
    A/2 + J ≤ p.B/2 ∧ p.F 0 x = Cap.clip p.B y

structure Motion : Prop where
  cap : p.B = b.B
  box : p.I = b.ends i
  first : Cap.Prefixes p.B (p.F 0) (points p.I)
  left : p.FirstRun b W i p.I.1
  right : p.FirstRun b W i p.I.2
  next : ∀ n < p.k, ∀ J, Admissible p.B p.F p.I n J →
    Cap.Prefixes p.B (p.F (n+1)) (points J) ∧
    ∀ z ∈ points J, |p.F n z| = p.B → Cap.Bridge p.B (p.F n z) (p.F (n+1) z)

theorem conditions (h : p.Motion b W i)
    (hs : 100*b.B ≤ b.value W i (b.ends i).1 ∧ 100*b.B ≤ -b.value W i (b.ends i).2) :
    p.Conditions := by
  rw [← h.box,← h.cap] at hs
  refine ⟨h.cap.symm ▸ b.pos.1,by rw [h.box]; exact b.ordered i,h.first,?_,?_,h.next⟩
  · obtain ⟨y,A,J,R,hr,hj,he⟩ := h.left
    exact ⟨_,y,A,J,R,by rw [one_mul]; exact hs.1,hr,hj,he⟩
  · obtain ⟨y,A,J,R,hr,hj,he⟩ := h.right
    exact ⟨_,y,A,J,R,by rw [neg_one_mul]; exact hs.2,hr,hj,he⟩
end Plan

structure Model (K : Type*) where
  plan : Cutoff → Plan
  record : Cutoff → ℝ → ℕ → K
  law : ℕ → K → Law
  mass : ℕ → K → ℝ
  valid : Cutoff → ℝ → ℕ → Prop
  /-- Exponential rate for the law comparison (BLtail). -/
  rate : ℝ
  /-- Additive mass error rate, which may depend on β in (Mhold). -/
  massRate : ℝ
  η : ℝ

/-- Exponent of the largest dyadic scale not exceeding the terminal length. -/
def Model.last {K : Type*} (_ : Model K) := Cutoff.last

variable {K : Type*} (d : Model K)
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ)

def parameter (i : Cutoff) (a : ℝ) := (d.plan i).base + i.width*a

def scheme : Scheme Cutoff K Laws where
  cutoff := Cutoff.approach u
  law i c := lawHomeo.symm (physicalLaw φ W i c)
  base i := (d.plan i).base
  width := Cutoff.width
  width_pos := Cutoff.width_pos
  data i a := d.record i (parameter d i a)
  coarse j x := lawHomeo.symm (d.law j x)
  mass := d.mass
  error j := Real.exp (-(d.rate/2) * scale j)
  drift j := scale j ^ (-(d.η/2))

/-- At the final vertex use the actual terminal law and displacement.
The last step combines the full interval ending at N_f with the remaining
part from N_f to F, which can have length zero. -/
def lawAt (i : Cutoff) (a : ℝ) (j : ℕ) : Laws :=
  lawHomeo.symm (if j < d.last i then d.law j (d.record i (parameter d i a) j)
    else physicalLaw φ W i (parameter d i a))

def V (i : Cutoff) (a : ℝ) (j : ℕ) : ℝ :=
  if j < d.last i then d.mass j (d.record i (parameter d i a) j) -
    d.mass j (d.record i (parameter d i 0) j) else a

def Alive (i : Cutoff) (a : ℝ) := d.valid i (parameter d i a)

/-- At an internal vertex the upper reading is already V(j+1).
At the final vertex one more measurement on the unrescaled mass
segment is needed, including the last fractional interval. -/
def Step (C : ℝ) (i : Cutoff) (a : ℝ) (j : ℕ) : Prop :=
  ∃ α e w : ℝ, 0 ≤ α ∧ α ≤ 1/2 ∧ 0 ≤ e ∧
    7*α ≤ C*scale j^(-d.η) ∧ 8*e ≤ C*Real.exp (-d.massRate*scale j) ∧
    Lifts.Interface α e (V d i a j) w ∧
    ((j+1 < d.last i ∧ w = V d i a (j+1)) ∨
      (j+1 = d.last i ∧ Lifts.Reading α e (V d i a (j+1)) w))

theorem Step.bound {d : Model K} {C : ℝ} {i : Cutoff} {a : ℝ} {j : ℕ}
    (h : Step d C i a j) :
    |V d i a j - V d i a (j+1)| ≤ C * scale j ^ (-d.η) * |V d i a (j+1)| +
      C * Real.exp (-d.massRate * scale j) := by
  obtain ⟨α,e,w,ha,hs,he,hα,hε,hi,hw⟩ := h
  let y := V d i a (j+1)
  have hr : |w-y| ≤ α*|y|+e := by
    rcases hw with ⟨_,rfl⟩ | ⟨_,hp⟩
    · rw [show V d i a (j+1) = y from rfl, sub_self,abs_zero]
      positivity
    · exact hp.endmass
  have hu : |w| ≤ 3/2*|y|+e := by
    linarith only [abs_sub_abs_le_abs_sub w y,hr,mul_le_mul_of_nonneg_right hs (abs_nonneg y)]
  change |V d i a j - y| ≤ C * scale j ^ (-d.η) * |y| + _
  linarith only [abs_sub_le (V d i a j) w y,hi.bound ha hs he,hr,
    mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_right hs he,
    mul_le_mul_of_nonneg_right hα (abs_nonneg y),hε]

def Adjacent (C R : ℝ) (i : Cutoff) (a : ℝ) (j : ℕ) : Prop :=
  Alive d i a (d.last i) ∧ ∀ l, j ≤ l → l < d.last i →
    Alive d i a (l+1) → |V d i a (l+1)| ≤ 2*R+1 →
    Alive d i a l ∧ Step d C i a l ∧
    RealAxis.Mesh (lawHomeo (lawAt d φ W i a l)) (lawHomeo (lawAt d φ W i a (l+1)))
      (C * Real.exp (-d.rate * scale l))

variable [TopologicalSpace K]
structure Control : Prop where
  rate : 0 < d.rate
  massRate : 0 < d.massRate
  power : 0 < d.η
  shooting : ∃ b : MassBox φ, ∀ᶠ i in Cutoff.approach u,
    b.Initial i → (d.plan i).Motion b W i
  continuous : ∀ j, Continuous (d.law j)
  coordinate : ∀ j, Continuous (d.mass j)
  localStep : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (d.plan i).Safe (d.plan i).base →
      ∀ a : ℝ, |a| ≤ R → Adjacent d φ W C R i a j

variable {d φ W u}
namespace Control
variable (h : Control d φ W u)
include h

theorem strips : ∀ᶠ i in Cutoff.approach u, (d.plan i).Conditions := by
  obtain ⟨b,hb⟩ := h.shooting
  filter_upwards [hb,b.faces W,b.initial] with i hi hs hm
  exact (d.plan i).conditions b W i (hi hm) hs

theorem outer : ∃ L : ℝ, ∀ᶠ i in Cutoff.approach u,
    - (L * Real.exp (2*i.length)) ≤ (d.plan i).I.1 ∧
    (d.plan i).I.2 ≤ L * Real.exp (2*i.length) := by
  obtain ⟨b,hb⟩ := h.shooting
  refine ⟨1+b.M,?_⟩
  filter_upwards [hb,b.outer,b.initial] with i hi hs hm
  rwa [(hi hm).box]
end Control

omit [TopologicalSpace K] in
theorem Model.covers (d : Model K) {u : ℝ} : ∀ᶠ i in Cutoff.approach u,
    scale (d.last i) ≤ i.length ∧ i.length < 2 * scale (d.last i) :=
  (Cutoff.length_tendsto.eventually (eventually_ge_atTop 1)).mono fun i hi => i.dyadic hi

omit [TopologicalSpace K] in
theorem Model.diverges (d : Model K) {u : ℝ} :
    Tendsto d.last (Cutoff.approach u) atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [d.covers,Cutoff.length_tendsto.eventually
    (eventually_gt_atTop (2*scale j))] with i hi hi'
  by_contra! hsmall
  linarith only [hi.2,hi',scale_mono hsmall.le]

private theorem envelope {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (C R : ℝ) :
    ∀ᶠ j in atTop, 2*C*Real.exp (-c*scale j) ≤ Real.exp (-(c/2)*scale j) ∧
      (2*C/(1-2^(-η))*R+2)*scale j^(-η) ≤ scale j^(-(η/2)) := by
  let L := 2*C/(1-2^(-η))*R+2
  have he : Tendsto (fun j => 2*C*Real.exp (-(c/2)*scale j)) atTop (𝓝 0) := by
    simpa using (scale_exp_tendsto (half_pos hc)).const_mul (2*C)
  have hp : Tendsto (fun j => L*scale j^(-(η/2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (half_pos hη)).comp scale_tendsto).const_mul L
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),
    hp.eventually (gt_mem_nhds zero_lt_one)] with j hj hj'
  constructor
  · have hh := mul_le_mul_of_nonneg_right hj.le (Real.exp_pos (-(c/2)*scale j)).le
    rwa [mul_assoc, ← Real.exp_add, show -(c/2)*scale j + -(c/2)*scale j = -c*scale j by ring,
      one_mul] at hh
  · have hh := mul_le_mul_of_nonneg_right hj'.le
      (Real.rpow_nonneg (scale_pos j).le (-(η/2)))
    rwa [mul_assoc, ← Real.rpow_add (scale_pos j),
      show -(η/2) + -(η/2) = -η by ring, one_mul] at hh

theorem Control.approximation (h : Control d φ W u) :
    (scheme d φ W u).IntervalApproximation := by
  refine ⟨fun j => lawHomeo.symm.continuous.comp (h.continuous j),h.coordinate,
    scale_exp_tendsto (half_pos h.rate),(tendsto_rpow_neg_atTop (half_pos h.power)).comp
      scale_tendsto,?_⟩
  intro i a m hi ha
  change Tendsto i atTop (Cutoff.approach u) at hi
  let R := |m|+1
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨C,hC,hstep⟩ := h.localStep R hr
  refine ⟨C,d.η,d.rate,d.massRate,hC,h.power,h.rate,h.massRate,?_⟩
  filter_upwards [hstep, envelope h.rate h.power C R,
    continue_bounded hC h.power h.massRate hr.le] with j hj henv hcont
  refine ⟨henv.1,henv.2,?_⟩
  have hR : ∀ᶠ n in atTop, |a n| < R := ha.abs.eventually (gt_mem_nhds (by unfold R; linarith))
  filter_upwards [hi.eventually hj,hi.eventually h.strips,hR,
    (d.diverges.comp hi).eventually (eventually_gt_atTop j)] with n hn hs hb hk
  let k := d.last (i n)
  change j < k at hk
  obtain ⟨hstart,hadj⟩ := hn ((d.plan (i n)).safe hs) (a n) hb.le
  have hv : V d (i n) (a n) k = a n := if_neg (lt_irrefl k)
  have hc := hcont k hk.le (V d (i n) (a n)) (Alive d (i n) (a n)) hstart
    (hv.symm ▸ hb.le) (fun l hjl hlk hl hb' => ⟨(hadj l hjl hlk hl hb').1,
      (hadj l hjl hlk hl hb').2.1.bound⟩)
  have step (l : ℕ) (hl : j ≤ l) (hl' : l < k) := hadj l hl hl'
    (hc (l+1) (Nat.le_succ_of_le hl) hl').1 (hc (l+1) (Nat.le_succ_of_le hl) hl').2.1
  refine ⟨k,hk.le, lawAt d φ W (i n) (a n), V d (i n) (a n),?_,?_,?_,hv,
    fun l hl hl' => (step l hl hl').2.2.distance, fun l hl hl' => (step l hl hl').2.1.bound⟩
  · unfold lawAt
    rw [if_pos hk]
    rfl
  · unfold lawAt
    rw [if_neg (lt_irrefl k)]
    rfl
  · exact if_pos hk

end Trajectory
end Critical
