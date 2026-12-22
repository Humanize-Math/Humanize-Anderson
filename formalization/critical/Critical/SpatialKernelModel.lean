import Critical.SpatialKernelRead
import Critical.ContactSurveyDomain

/-! A dyadic quarter response is read from the tape up to its
last inserted mask. In the zero-insertion case only the initial
field is used. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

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

open Method.MeanPath

theorem same_entry {Z' : Type} [MeasurableSpace Z'] {y : Contact Z β}
    {v : Contact Z' β} {z : Z} {u : Z'} (he : y.a = v.a) (ht : y.S = v.S)
    (ha : y.b.A z = v.b.A u) :
    y.rawKernel (le_refl (1/4:ℝ)) z = v.rawKernel (le_refl (1/4:ℝ)) u := by
  have hs : y.s = v.s := neg_injective (Real.exp_injective
    ((sq_eq_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).mp ht))
  have hg : y.G z = v.G u := by
    have hh := y.inverse z
    rw [Contact.T,he,hs,ha] at hh
    exact hh.unique (v.inverse u)
  have hv : y.quarterVector = v.quarterVector := by
    cases y
    cases v
    dsimp only at hs he
    subst_vars
    rfl
  funext ⟨p,q⟩
  rw [y.quarter_sandwich,v.quarter_sandwich,hv,he,hs,hg,ht]

def Represented (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m)
    (l : ℕ) (s A C c : ℝ) :=
  ∃ k < a.r.k, Real.sqrt (a.r.t (k+1)) ≤ 2*s ∧ m.padding φ a.i a.r k ≤ A*s ∧
    ∃ Y : Tape k → Edge → ℂ, LocalKernel Y s A C c ∧ (∀ z, Continuous (Y z)) ∧
      ∀ y, Frozen a l s y → ∀ z, y.rawKernel (le_refl (1/4:ℝ)) z =
        Y (m.data Wn φ a.i a.r k z)

theorem step_short (T : ℝ) (i : ℕ) :
    stepRadius T i ^ 2 ≤ time (-T) := by
  rw [step_sq,quarterTime,time,neg_neg,show 2*T = T+T by ring,Real.exp_add,
    ← sq,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (le_trans (by norm_num : (3:ℝ) ≤ 4)
    ((pow_one (4:ℝ)).ge.trans (pow_le_pow_right₀ (by norm_num) (Nat.succ_pos i)))) (sq_nonneg _)

def earlier (hf : Face a T j) (hi : a.τ ≤ quarterTime T i) : SectionAt a.r where
  k := lastAt a.r j (stepRadius T i ^ 2)
  stop := (last_le _ _ _).trans hf.bound
  s := -Real.log (stepRadius T i)
  before := by
    rw [time,neg_neg,Real.exp_log (step_pos T i)]
    apply at_last
    rw [step_sq]
    exact hi.trans (le_mul_of_one_le_left (quarter_pos _ _).le (by norm_num))
  after := by
    rw [time,neg_neg,Real.exp_log (step_pos T i)]
    exact close_last hf.bound ((step_short T i).trans (a.r.onArc hf.bound hf.inside).after)
  short := by
    rw [time,neg_neg,Real.exp_log (step_pos T i)]
    exact (step_short T i).trans (a.r.onArc hf.bound hf.inside).short

theorem represented (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (prof : m.Profiles) (L B : ℝ) :
    ∃ A C c : ℝ, 1 ≤ A ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ N in atTop,
    ∀ {a : Course (Space Ω) m} {J T} {j i : ℕ}, a.N = N →
      AdmissibleRecord Wn φ q m L B J a → Face a T j → a.τ ≤ quarterTime T i →
      Represented Wn φ a (lastAt a.r j (stepRadius T i ^ 2)) (stepRadius T i) A C c := by
  obtain ⟨A,C,c,hA,hC,hc,h⟩ := m.quarter_locality Wn φ q (L := L) (B := B) prof
  refine ⟨A,C,c,hA,hC,hc,?_⟩
  filter_upwards [h] with N hn
  intro a J T j i hN ho hf hi
  suffices hh : ∀ u : SectionAt a.r,
      Represented Wn φ a u.k (Real.sqrt (time u.s)) A C c by
    have hw : Real.sqrt (time (earlier hf hi).s) = stepRadius T i := by
      rw [earlier,time,neg_neg,Real.exp_log (step_pos T i),Real.sqrt_sq (step_pos T i).le]
    have he := hh (earlier hf hi)
    rwa [hw] at he
  intro u
  obtain ⟨M,p,r,h,ht,hp,hd,_,_,_,rfl⟩ := ho
  change M = N at hN
  subst M
  let k := u.k-1
  let y := m.tapeContact Wn φ q p r h ht hp hd u k
  obtain ⟨ha,hb⟩ := hn p r h ht hp hd u
  have hj : k < r.k := prior_index Wn φ q p r h u
  have hw : r.t (k+1) ≤ 2^2*time u.s := by
    refine (r.drift _ hj).2.trans ?_
    have hl := (r.increasing (show k ≤ u.k from Nat.sub_le _ _) u.stop).trans u.before
    exact mul_le_mul (by linarith only [q.setup.small]) hl (r.pos _).le (by norm_num)
  refine ⟨k,hj,Real.sqrt_le_iff.mpr ⟨by have := time_pos u.s; positivity,by rw [mul_pow,Real.sq_sqrt (time_pos u.s).le]; exact hw⟩,ha,_,hb,?_,?_⟩
  · intro z
    exact continuous_physicalHeatSmoothedKernel y.strip_pos _
  intro w hw z
  have hu : time u.s = (Real.sqrt (time u.s))^2 := (Real.sq_sqrt (time_pos _).le).symm
  refine same_entry (v := y) hw.symbol (hw.time.trans hu.symm) ?_
  rw [hw.phase]
  let d := p.kinetic
  let g := Readout.reference p
  let hl := h.good.2.1.1
  change (m.prior Wn r g hl (original Wn φ p.i B p.c d) u.k).A z =
    (m.startAt p.i r B p.c d g hl (u.k-1) u.k).A (m.data Wn φ p.i r (u.k-1) z)
  cases u.k with
  | zero => rfl
  | succ k => exact (m.same_sample Wn φ p.i r B p.c d g hl k z (fun _ => true)).symm

end Critical.Shield.Spatial
