import Critical.ResetBridge
import Critical.ResetAvailable

/-! At an integer length the two prescriptions use the same physical
input, different heat widths, and microscopic times whose ratio is at
most exp 2. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 45000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {t : ℝ}

theorem clocks (s : Gauge W φ m B N) (s' : Gauge W φ m B M) (x : Trajectory.Body)
    (hl : N ≤ M) (hu : M ≤ (⌊N⌋₊:ℝ)+1) :
    (s.rolling M x).i = (s'.sample x).i ∧ Same (s.rolling M x) (s'.sample x) ∧
      Same (s'.sample x) (s.rolling M x) := by
  let b := record s'.pos x
  have hh (A : ℝ) (hp : 0 < A) (ha : A = M) :
      let d := record hp x
      d.i = b.i ∧ Readout.reference d = Readout.reference b ∧
        Seed.sample φ (Seed.copy W 0) B d.i d.c d.kinetic =
        Seed.sample φ (Seed.copy W 0) B b.i b.c b.kinetic := by
    subst A
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨hi,ha,hd⟩ := hh _ (s.pos.trans_le (le_max_left N M)) (max_eq_right hl)
  have he : (s'.sample x).τ ≤ (s.rolling M x).τ ∧
      (s.rolling M x).τ ≤ 9*(s'.sample x).τ := by
    change micro (2+1) B b.i ≤ s.startTime ∧ _
    change _ ∧ s.startTime ≤ 9*micro (2+1) B b.i
    rw [Gauge.startTime,micro,micro,record_length,record_length]
    have h₀ := (s.start 0).hb
    have hu' := (Nat.floor_le s'.pos.le).trans hu
    have hl' : (⌊N⌋₊:ℝ) ≤ ⌊M⌋₊ := by exact_mod_cast Nat.floor_mono hl
    have ht : 0 ≤ 8*(2+1+B+1) := by positivity
    constructor
    · exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hl'])) ht
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ht
    have hx : Real.exp 2 ≤ 9 := by
      have hy := Real.exp_bound_div_one_sub_of_interval
        (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
      have hh := pow_le_pow_left₀ (Real.exp_pos _).le hy 16
      rw [← Real.exp_nat_mul,show ((16:ℕ):ℝ)*(1/8) = 2 by norm_num] at hh
      exact hh.trans (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hu']
  have hb : (s.rolling M x).pre 0 = (s'.sample x).pre 0 := hd
  refine ⟨hi,⟨ha,hb,he.2⟩,ha.symm,hb.symm,he.1.trans ?_⟩
  exact le_mul_of_one_le_left s.startTime_pos.le (by norm_num)

def Managed (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (M : ℝ) (j : ℕ) (t : ℝ) :=
  ∀ y : Contact (Space Ω) β, Solution a j t y →
    Chargeable (supply P) y.response a.τ (2/β) β M

theorem actual_on (s : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hj : Face (s.sample x) t j) :
    ∃ z, Solution (s.sample x) j t z := by
  have he : (s.sample x).r.k = s.grid.k ∧ (s.sample x).r.t = s.grid.t := s.mesh_eq x
  have hh := hj.inside
  unfold Mesh.arc Mesh.logPoint at hh
  rw [he.2,he.1] at hh
  exact actual_solution s hx (hj.bound.trans_eq he.1) hh

theorem rolling_on (s : Gauge W φ m B N) (hx : Trajectory.Body.Safe β J M x)
    (hl : N ≤ M) (hu : M ≤ (⌊N⌋₊:ℝ)+1) (hi : Face (s.rolling M x) t i) :
    ∃ y, Solution (s.rolling M x) i t y :=
  rolling_solution s hx hl hu hi.bound hi.inside

theorem variance_lower (s : Gauge W φ m B M) (x : Trajectory.Body) :
    M⁻¹ ≤ (s.sample x).i.variance := by
  let p := record s.pos x
  change M⁻¹ ≤ p.g^2
  rw [inv_le_iff_one_le_mul₀ s.pos,mul_comm]
  have h₁ := one_le_pow₀ (n := 2) p.coupling_scale
  rwa [mul_pow,Real.sq_sqrt s.pos.le] at h₁

theorem small_error (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) :
    ∀ᶠ M in atTop, ∀ {N B J : ℝ} (s : Gauge W φ m B N) (s' : Gauge W φ m B M)
      {x : Trajectory.Body} {i j : ℕ} {t : ℝ},
      N ≤ M → M ≤ (⌊N⌋₊:ℝ)+1 → Trajectory.Body.Safe β J M x →
      Face (s.rolling M x) t i → Face (s'.sample x) t j →
      Paid W (s.rolling M x) ⌊N⌋₊ i → priorSafe (s'.sample x) P j →
      Managed (s.rolling M x) P M i t → Managed (s'.sample x) P M j t →
      |heightAt (s.rolling M x) P i t - heightAt (s'.sample x) P j t| ≤
        (s'.sample x).i.variance := by
  filter_upwards [compare P q,
    eventually_poly (show 0 < β/60 by have := q.beta; positivity) 1 1] with M h hm
  intro N B J s s' x i j t hl hu hx hi hj hp hq ha hb
  obtain ⟨y,hy⟩ := rolling_on s hx hl hu hi
  obtain ⟨z,hz⟩ := actual_on s' hx hj
  obtain ⟨_,he,hf⟩ := clocks s s' x hl hu
  refine (h (rolling_schedule s x hl hu) (actual_schedule s' x) he hf hi.bound hj.bound hy hz
    hp (paid_record (s'.valid hx) hj.bound hq) (ha y hy) (hb z hz)).trans ?_
  rw [one_mul,pow_one] at hm
  rw [show -(β*M)/60 = -(β/60*M) by ring,Real.exp_neg]
  exact (inv_anti₀ s'.pos hm).trans (variance_lower s' x)

end Critical.Shield.Reset
