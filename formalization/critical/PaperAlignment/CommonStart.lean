import PaperAlignment.CommonBudget
import Critical.ResetResults

/-! The initial bound follows from the mass term of the clipped
potential. The same noise, width and reference are used on both meshes. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


private theorem initial_mass (B : ℝ) (i : Cutoff) (c v : ℝ)
    (d d' : Modes.Kinetic) (z : Space Ω) :
    ‖(Seed.sample φ (Seed.copy W 0) B i c d).V z -
        (Seed.sample φ (Seed.copy W 0) B i v d').V z‖ ≤ |c-v| := by
  let z' := Resampling.field φ (Seed.copy W 0) i z
  let f (x : ℝ) := clampedPotential B i.strength i.ε z' -
    ContinuousMap.const UnitTorus ((x-1:ℝ):ℂ)
  change ‖-torusMultiplicationCLM (L := 1) (f c) - -torusMultiplicationCLM (L := 1) (f v)‖ ≤ _
  rw [neg_sub_neg,← map_sub,torusMultiplicationCLM_apply]
  apply (torusMultiplication_norm_le _).trans
  apply (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
  intro y
  dsimp only [f]
  rw [sub_sub_sub_cancel_left,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    ContinuousMap.const_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    sub_sub_sub_cancel_right]

/-- Two states have the same coupling and kinetic matrix and can have
different masses. The amplitude of the mass error is exactly one. -/
theorem actual_start (s v : Gauge W φ m B M) {x' : Trajectory.Body}
    (hx : Trajectory.Body.Safe β J M x) (hx' : Trajectory.Body.Safe β J M x')
    (he : x.2 = x'.2) :
    (s.sample x).a = (v.sample x').a ∧
    (∀ w, ‖((s.sample x).pre 0).V w - ((v.sample x').pre 0).V w‖ ≤ |x.1-x'.1|) ∧
    (s.sample x).τ = (v.sample x').τ := by
  let p := record s.pos x
  let p' := record v.pos x'
  have hi : p.i = p'.i := by
    dsimp only [p,p']
    rw [exact_record _ _ hx.toInside,exact_record _ _ hx'.toInside]
    rcases x with ⟨c,u⟩
    rcases x' with ⟨v,u'⟩
    change u = u' at he
    subst u'
    rfl
  have hg : p.G = p'.G := by
    rw [show p.G = G x from (values _ _ hx.toInside).2.2,
        show p'.G = G x' from (values _ _ hx'.toInside).2.2]
    rcases x with ⟨c,u⟩
    rcases x' with ⟨v,u'⟩
    change u = u' at he
    subst u'
    rfl
  refine ⟨?_,fun w => ?_,?_⟩
  · change matrixHeat p.G (matrixCube_of_upper p.symm p.cube) =
      matrixHeat p'.G (matrixCube_of_upper p'.symm p'.cube)
    congr 1
  · change ‖(Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic).V w -
      (Seed.sample φ (Seed.copy W 0) B p'.i p'.c p'.kinetic).V w‖ ≤ _
    rw [hi,show p.c = x.1 from (values _ _ hx.toInside).1,
      show p'.c = x'.1 from (values _ _ hx'.toInside).1]
    exact initial_mass B p'.i x.1 x'.1 p.kinetic p'.kinetic w
  · exact congrArg (micro (2+1) B) hi

theorem actual_common (s v : Gauge W φ m B M) {x' : Trajectory.Body}
    (hx : Trajectory.Body.Safe β J M x) (hx' : Trajectory.Body.Safe β J M x')
    (he : x.2 = x'.2) : Common (s.sample x) (v.sample x') |x.1-x'.1| := by
  obtain ⟨h,h',ht⟩ := actual_start s v hx hx' he
  have hp := Real.exp_pos (-6*(s.sample x).N)
  have hc := hp.trans_le (actual_schedule s x).bottom
  refine ⟨h,abs_nonneg _,h',?_,?_⟩ <;> linarith only [ht,hc]

theorem rolling_common (s : Gauge W φ m B N) (v : Gauge W φ m B M)
    {x' : Trajectory.Body} (hl : N ≤ M) (hu : M ≤ (⌊N⌋₊:ℝ)+1)
    (hx : Trajectory.Body.Safe β J M x) (hx' : Trajectory.Body.Safe β J M x')
    (he : x.2 = x'.2) : Common (s.rolling M x) (v.sample x') |x.1-x'.1| := by
  obtain ⟨_,ha,hb⟩ := clocks s v x hl hu
  obtain ⟨h,h',ht⟩ := actual_start v v hx hx' he
  refine ⟨ha.symbol.trans h,abs_nonneg _,?_,?_,?_⟩
  · rw [ha.start]
    exact h'
  · rw [← ht]
    exact ha.time
  · rw [← ht]
    exact hb.time

end Critical.Shield.Reset
