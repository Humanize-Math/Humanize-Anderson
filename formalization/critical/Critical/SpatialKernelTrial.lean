import Critical.SpatialKernelCount

/-! A violation at an intermediate radius induces a trial at the
next scheduled time. No correction intervenes between the two. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 150000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}

theorem before (hf : Face a T j) (hi : a.τ ≤ quarterTime T i) :
    lastAt a.r j (stepRadius T i ^ 2) < j := by
  let r := stepRadius T i
  have hh : r^2 ≤ 3/4*time (-T) := by
    unfold r
    rw [step_sq,quarterTime,time,neg_neg,show 2*T = T+T by ring,Real.exp_add,
      ← sq,← mul_div_assoc,div_le_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((pow_one (4:ℝ)).ge.trans (pow_le_pow_right₀ (by norm_num) (Nat.succ_pos i)))
      (by positivity : 0 ≤ 3/4*Real.exp T ^2))
    exact le_of_eq (by ring)
  have he : r^2 < a.r.t j := by
    refine hh.trans_lt ((mul_le_mul_of_nonneg_left
      (a.r.onArc hf.bound hf.inside).after (by norm_num : (0:ℝ) ≤ 3/4)).trans_lt ?_)
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left (a.r.pos _) (by linarith only [q.setup.small])
  refine lt_of_le_of_ne (last_le _ _ _) fun hj => ?_
  have hτ : a.τ ≤ r^2 := by
    rw [show r^2 = 3*quarterTime T i from step_sq _ _]
    exact hi.trans (le_mul_of_one_le_left (quarter_pos _ _).le (by norm_num))
  have h := at_last (r := a.r) j hτ
  change a.r.t (lastAt a.r j (stepRadius T i ^ 2)) ≤ r^2 at h
  rw [hj] at h
  exact not_lt_of_ge h he

def flash (v : Visit (law P : Measure (Space Ω)) scope) (s D d : ℝ) :=
  elevated v.p v.j s D d v.site.z

structure Challenge (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (D d κ : ℝ) (v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B))
    (E : Set (Space Ω)) (s : ℝ) : Prop where
  observed : ObservedRecord Wn φ q m L B J rates v.p v.j
  positive : 0 < s
  lower : s ≤ v.radius
  upper : v.radius ≤ 2*s
  reads : ∃ x, Reads Wn φ v.p x (κ*v.radius) E
  large : Real.exp (-48*v.p.i.length) ≤ (supply P).real E
  joint : Real.exp (-κ*v.p.i.length)*(supply P).real E ≤
    (supply P).real (E ∩ flash v s (D+2) d)

theorem challenge (hk : 0 < κ)
    (ha : AdmissibleRecord Wn φ q m L B J a) (hf : Face a T j)
    (hs : priorSafe a P j) (hc : withinCap a P (rates.height φ β J*a.i.variance) j)
    (he : ¬QuietPeaks Wn φ a j T D d κ) :
    ∃ (v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B)) (E : Set (Space Ω)) (s : ℝ), v.p.i.length = a.i.length ∧ Challenge Wn φ m L B J rates D d κ v E s := by
  unfold QuietPeaks Bounds at he
  dsimp only at he
  push_neg at he
  obtain ⟨i,hi,x,E,hE,h⟩ := he
  let s := stepRadius T i
  let l := lastAt a.r j (s^2)
  have hl : l < j := before hf hi
  let v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B) :=
    ⟨a,ha.origin,l,hl.trans_le hf.bound,(a.r.tiles l).label x,
      fun i hi => (hs _ (hi.trans hl)).safe⟩
  have hpos : 0 < s := step_pos T i
  have hlow : s ≤ v.radius := Real.le_sqrt_of_sq_le
    (last_lt (r := a.r) (j := j) (s := s^2) (Nat.lt_succ_self l) hl).le
  have hup : v.radius ≤ 2*s := by
    have hu : a.τ ≤ s^2 := by
      rw [show s^2 = 3*quarterTime T i from step_sq _ _]
      exact hi.trans (le_mul_of_one_le_left (quarter_pos _ _).le (by norm_num))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow]
    exact (a.r.drift _ (hl.trans_le hf.bound)).2.trans
      (mul_le_mul (by linarith only [q.setup.small]) (at_last j hu) (a.r.pos _).le (by norm_num))
  rw [Set.inter_comm] at h
  have hz : 0 ≤ Real.exp (-κ*a.i.length)*(supply P).real E :=
    mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  refine ⟨v,E,s,rfl,⟨ha,fun i hi => hs _ (hi.trans hl),fun i hi => hc _ (hi.trans_le hl)⟩,
    hpos,hlow,hup,⟨x,hE.mono (mul_le_mul_of_nonneg_left hlow hk.le)⟩,
    ((le_add_of_nonneg_left hz).trans h.le).trans (measureReal_mono inter_subset_left),
    ((le_add_of_nonneg_right (Real.exp_pos _).le).trans h.le).trans (measureReal_mono ?_)⟩
  refine Set.inter_subset_inter_right _ ?_
  rintro z ⟨y,hy,p,h₁,h₂,hp⟩
  have hx : dist x v.site.z ≤ v.radius := (a.r.tiles l).near x
  have hu (w : UnitTorus) (hw : dist w x < D*s) : dist w v.site.z < (D+2)*s :=
    (dist_triangle w x _).trans_lt ((add_lt_add_of_lt_of_le hw (hx.trans hup)).trans_eq (by ring))
  exact ⟨y,hy,p,hu _ h₁,hu _ h₂,hp⟩
end Critical.Shield.Spatial
