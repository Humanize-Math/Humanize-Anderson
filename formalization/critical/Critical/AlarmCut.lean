import Critical.AlarmMesh

/-! The retained prefix at the mesoscopic cut.  Choose the last mesh
time at or below the cut, so an insertion exactly there is included.
The screened inverse exists pointwise and is measurable. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {β : ℝ} {s : Setup β} {m : Method s}
  {μ : Measure Z} {valid : Course Z m → Prop}

structure Regular (p : Course Z m) : Prop where
  large : 1 < p.i.length
  margin : ∀ j < p.r.k, 1+p.x-elapsed p.i p.τ (p.r.t (j+1)) ∈
    Set.Icc (β/3) (1+2*β/1000)
  gap : ∀ k < p.r.k, ∀ t, p.r.t k ≤ t → t ≤ p.r.t (k+1) →
    ∀ z, Screen.Lower p.a (Screen.form ((p.pre k).A z)) t (10*s.δ)

theorem physical_regular {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
    {L B N c x : ℝ} {i : Cutoff} {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i))
    (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B)
    (start : Start φ (Seed.copy W 0) q.setup L B N i)
    (hp : Principal (matrixKinetic G hG)) (hm : |c-1| ≤ L/i.ε^2)
    (hx : |x| ≤ 2*β/1000) :
    Regular (physical W φ m L B N i c x hG hn r) := by
  refine ⟨?_,fun j hj => margin_interval r j hj start.hl start.hb start.high start.offset hx,?_⟩
  · change 1 < i.length
    linarith only [start.hl,start.hb,start.low,start.bottom]
  · intro k hk t hl hu z
    let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
    exact m.gap W r hG hn d fit start.good rfl hp (seed_commutes φ (Seed.copy W 0) B i c _)
      z (start.clipped hm _ _) k hk.le t hl (hu.trans (r.drift k hk).2)

namespace Visit
variable (v : Visit μ valid)

def time := v.p.r.t (v.j+1)
def cut := (v.p.i.length^(-20:ℝ) * Real.sqrt v.time)^2

theorem positive : 0 < v.cut :=
  sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos v.p.i.length_pos _) (Real.sqrt_pos.mpr (v.p.r.pos _)))

structure Retained where
  k : ℕ
  prior : k ≤ v.j
  start : v.p.r.t k ≤ v.cut
  next : v.cut < v.p.r.t (k+1)
  stage : ∀ z, Stage v.p.a ((v.p.pre k).A z) v.cut (10*s.δ)

theorem retain (hv : Regular v.p) (hcut : v.p.τ ≤ v.cut) : Nonempty v.Retained := by
  have ht : v.cut < v.p.r.t (v.j+1) := by
    have hu := Real.rpow_lt_one_of_one_lt_of_neg hv.large (by norm_num : (-20:ℝ) < 0)
    have hw : 0 < v.time := v.p.r.pos _
    refine lt_of_lt_of_eq ?_ (Real.sq_sqrt hw.le)
    exact pow_lt_pow_left₀ (mul_lt_of_lt_one_left (Real.sqrt_pos.mpr hw) hu)
      (mul_nonneg (Real.rpow_pos_of_pos v.p.i.length_pos _).le (Real.sqrt_nonneg _)) (by decide)
  have he : ∃ k : ℕ, v.cut < v.p.r.t (k+1) := ⟨v.j,ht⟩
  let k := Nat.find he
  have hk : k ≤ v.j := Nat.find_min' he ht
  have hh : k < v.p.r.k := hk.trans_lt v.inside
  have hu : v.cut < v.p.r.t (k+1) := Nat.find_spec he
  have hl : v.p.r.t k ≤ v.cut := by
    by_cases hz : k = 0
    · rwa [hz,v.p.r.start]
    have hn : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hz) zero_lt_one
    have hb := le_of_not_gt (Nat.find_min he hn)
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)] at hb
  exact ⟨⟨k,hk,hl,hu,fun z => Classical.choice
    (Alarm.stage (v.p.pre k) z v.positive (mul_pos (by norm_num) s.pos)
      (hv.gap k hh _ hl hu.le z))⟩⟩

namespace Retained
variable {v} (r : v.Retained)

def inverse (z : Z) := (r.stage z).R

theorem measurable : Measurable r.inverse :=
  (v.p.pre r.k).inverse_measurable (Screen.corr v.p.a v.cut) (fun z => (r.stage z).eqn)

def effective (z : Z) : UnitTorusOperator :=
  let U := (v.p.pre r.k).V z;
  -U + U * r.inverse z * U

def entry (F G : UnitTorusL2) (z : Z) := v.time * (⟪F,r.effective z G⟫_ℂ).re

def centered (F G : UnitTorusL2) (z : Z) :=
  r.entry F G z - ∫ w, r.entry F G w ∂μ

end Retained
end Visit
end Critical.Shield.Alarm

