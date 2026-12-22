import PaperAlignment.FormArcOperators

/-! Physical observation on a closed arc, including the final post-insertion singleton. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ENNReal
local instance arcWeakTop : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
local instance arcWeakOne : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance arcWeakSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}


namespace ArcRead
variable {x : ℝ} {w : Visit (supply P) (CourseRange W φ m L B)}
open RealAxis.HeatSymbol

variable {α : ℝ} (ha : 0 < α)

structure Slice (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) where
  a : Course (Space Ω) m
  j : ℕ
  x : ℝ
  y : UnitTorus
  ω : Space Ω
  origin : a.Origin W φ L B
  inside : j ≤ a.r.k
  arc : x ∈ a.r.arc j

namespace Slice
variable (d : Slice W φ m L B)

def now := resolvent d.a d.j d.x d.y d.ω
def start := resolvent d.a d.j (d.a.r.logPoint d.j) d.y d.ω
def smoothed (ha : 0 < α) := potential d.a d.j d.x d.y d.ω ha
def test (ha : 0 < α) := response d.a d.j d.x d.y d.ω ha
def marks (ha : 0 < α) := marked d.a d.j d.x d.y d.ω ha

theorem now_bound : ‖d.now‖ ≤ (10*q.setup.δ)⁻¹ :=
  resolvent_bound d.origin d.inside d.arc d.y d.ω

theorem start_bound : ‖d.start‖ ≤ (10*q.setup.δ)⁻¹ :=
  resolvent_bound d.origin d.inside (d.a.r.arc_left _) d.y d.ω

theorem smooth_bound : ‖d.smoothed ha‖ ≤
    (Medium.ceiling α (10*q.setup.δ)+1)*(2*(1+α⁻¹)+1) :=
  potential_bound d.origin d.inside d.arc d.y d.ω ha

theorem marks_bound : ‖d.marks ha‖ ≤ Medium.ceiling α (10*q.setup.δ)^2 :=
  marked_bound d.origin d.inside d.arc d.y d.ω ha

theorem test_pair (f g : EuclideanRealL2) :
    ⟪f,d.marks ha g⟫_ℝ = ⟪d.test ha f,d.test ha g⟫_ℝ := by
  rw [marks,marked,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

end Slice

structure Limits (ha : 0 < α) (w : ℕ → Slice W φ m L B) where
  R : RealOp
  Q : RealOp
  V : RealOp
  D : RealOp
  now : ∀ f g, Tendsto (fun n => ⟪f,(w n).now g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ)
  post : ∀ f g, Tendsto (fun n => ⟪f,(w n).start g⟫_ℝ) atTop (𝓝 ⟪f,Q g⟫_ℝ)
  potential : ∀ f g, Tendsto (fun n => ⟪(w n).smoothed ha f,g⟫_ℝ) atTop (𝓝 ⟪V f,g⟫_ℝ)
  marked : ∀ f g, Tendsto (fun n => ⟪(w n).test ha f,(w n).test ha g⟫_ℝ) atTop (𝓝 ⟪f,D g⟫_ℝ)

theorem extract (w : ℕ → Slice W φ m L B) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Nonempty (Limits ha (w ∘ ρ)) := by
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  have hd := mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos
  have hp := Medium.ceiling_nonneg ha hd
  let C := (Medium.ceiling α (10*q.setup.δ)+1)*(2*(1+α⁻¹)+1)
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨r,R,hr,_,hR⟩ := exists_weak_operator_subsequence_real (inv_pos.mpr hd).le
    (fun n => (w n).now) (fun n => (w n).now_bound)
  obtain ⟨s,Q,hs,_,hQ⟩ := exists_weak_operator_subsequence_real (inv_pos.mpr hd).le
    (fun n => (w (r n)).start) (fun n => (w (r n)).start_bound)
  obtain ⟨t,V,ht,_,hV⟩ := exists_weak_operator_subsequence_real hc
    (fun n => (w (r (s n))).smoothed ha) (fun n => (w (r (s n))).smooth_bound ha)
  obtain ⟨u,D,hu,_,hD⟩ := exists_weak_operator_subsequence_real (sq_nonneg _)
    (fun n => (w (r (s (t n)))).marks ha) (fun n => (w (r (s (t n)))).marks_bound ha)
  refine ⟨r ∘ s ∘ t ∘ u,hr.comp (hs.comp (ht.comp hu)),⟨⟨R,Q,V,D,
    fun f g => (hR f g).comp (hs.comp (ht.comp hu)).tendsto_atTop,
    fun f g => (hQ f g).comp (ht.comp hu).tendsto_atTop,?_,?_⟩⟩⟩
  · intro f g
    simpa only [Function.comp_apply,real_inner_comm g] using (hV g f).comp hu.tendsto_atTop
  · intro f g
    simpa only [Function.comp_apply,Slice.test_pair] using hD f g

end ArcRead
end Critical.Shield.Alarm.Selection
