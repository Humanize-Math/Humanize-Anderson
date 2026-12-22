import Critical.JointHighIncrements
import Critical.JointPeelControl
import Critical.ContactEighthVisit

/-! A scan through the still earlier stages. The auxiliary visit is
used for its time interval only. The physical observation center and
the observation radius are kept independent of its tile label. -/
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
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall.Source.Scan

namespace Journey
variable (a : Journey v W φ L B J rates e K)

def visit (n : ℕ) : Visit (law P : Measure (Space Ω))
    (fun p : Course (Space Ω) m => p.Origin W φ (L+1) B) where
  p := (v n).a
  allowed := (a.valid n).record.origin
  j := (v n).prev 0
  inside := a.earlier_mesh n 0
  u := ((v n).a.r.tiles ((v n).prev 0)).label (v n).u
  past _ hi := ((a.valid n).safe _ (hi.trans (a.earlier n 0))).safe

theorem delayed_before (n j : ℕ) : (v n).prev j ≤ (a.visit n).j :=
  Nat.sub_le_sub_left (by omega : 0+2 ≤ j+2) _

theorem rlog (n i : ℕ) (hi : i ≤ (a.visit n).j+1) :
    (full (a.visit n)).logRadius i = (v n).a.r.logPoint i := by
  rw [Mesh.logPoint,min_eq_left (show i ≤ (v n).a.r.k from hi.trans (a.visit n).inside)]
  rfl

include a in
theorem radius (n j : ℕ) :
    Real.exp ((v n).date j) ≤ Real.exp (v n).x := by
  have hh : (v n).prev j+1 ≤ (v n).j := a.earlier n j
  exact Real.exp_le_exp.mpr (((v n).a.r.logPoint_mono hh).trans (a.valid n).arc.1)

include a in
theorem ratio_eq (n j : ℕ) :
    Real.exp ((v n).date j)/Real.exp (v n).x = (v n).relative j := by
  have he := (v n).date_time j (a.earlier_mesh n j)
  rw [relative,← he,Real.sqrt_div (Mass.pos _).le,radiusTime,radiusTime,
    Real.sqrt_sq (Real.exp_pos _).le,Real.sqrt_sq (Real.exp_pos _).le]

theorem interval_of_arc (n i : ℕ) (hi : i ≤ (a.visit n).j) {x : ℝ}
    (hx : x ∈ (v n).a.r.arc i) :
    x ∈ Icc ((full (a.visit n)).logRadius i) ((full (a.visit n)).logRadius (i+1)) := by
  rw [a.rlog _ _ (Nat.le_succ_of_le hi),a.rlog _ _ (Nat.succ_le_succ hi)]
  exact hx

theorem below (n : ℕ) : (v n).fine ≤ (v n).firstDate := by
  rw [firstDate]
  split
  · exact le_rfl
  · rename_i h; exact (lt_of_not_ge h).le

theorem layout (j : ℕ) :
    ∀ᶠ n in atTop, Scan.Segment (full (a.visit n)) (v n).index ((v n).prev j)
      (v n).firstDate ((v n).date j) (Real.exp (v n).x) 20 := by
  filter_upwards [a.earlier_index j,a.large.eventually_ge_atTop 2] with n hn hN
  let b := v n
  let r := full (a.visit n)
  have hj : b.prev j ≤ r.k := a.delayed_before n j
  have hi := hn.trans hj
  have hc : b.firstDate ∈ Icc (r.logRadius b.index) (r.logRadius (b.index+1)) := by
    have h := (a.valid n).segment_mem hN b.index
    rw [segment,if_pos rfl] at h
    exact a.interval_of_arc _ _ hi h
  have h₀ : b.date j ∈ Icc (r.logRadius (b.prev j)) (r.logRadius (b.prev j + 1)) :=
    a.interval_of_arc n _ hj (b.a.r.arc_right _)
  have hu : b.firstDate ≤ b.date j :=
    hc.2.trans ((a.rlog n _ (Nat.succ_le_succ hi)).le.trans
      (b.a.r.logPoint_mono (Nat.succ_le_succ hn)))
  refine ⟨hn,hj,hc,h₀,hu,a.radius n j,?_⟩
  have hh : b.date j ≤ b.x := Real.exp_le_exp.mp (a.radius n j)
  have hl : r.logRadius b.index ≤ b.x := hc.1.trans (hu.trans hh)
  have hf := below (v := v) n
  change Real.log (b.N^(-20:ℝ)*Real.exp b.x) ≤ b.firstDate at hf
  have h₁ : 0 < b.N := b.a.i.length_pos
  rw [Real.log_mul (Real.rpow_pos_of_pos h₁ _).ne' (Real.exp_pos _).ne',
    Real.log_rpow h₁,Real.log_exp] at hf
  change 1 + |Real.log (Real.exp (r.logRadius b.index)/Real.exp b.x)| ≤ 20*(1+Real.log b.N)
  rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp,
    abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith only [hf,hc.2,duration r (j := b.index) hi]

theorem point_estimates {u : TailRange} {H : ℝ} (hK : H ≤ K)
    (hp : ∀ᶠ N in atTop, ∀ {m : Method q.setup} {p : Course (Space Ω) m}, p.i.length = N →
      AdmissibleRecord W φ q m L B J p →
      ∀ {i}, i ≤ p.r.k → ∀ {x}, x ∈ p.r.arc i →
      PeelPoints p P i x e.f e.z H e.c → ∀ K', NearPoints p P i x u.f u.z K' u.c) :
    Scan.PointEstimates a.visit u.f u.z u.c := by
  apply Scan.point_estimates (fun n => (a.visit n).allowed)
  intro D _
  filter_upwards [a.large.eventually hp] with n hn
  intro i hi x hx
  have ht := hi.trans_lt (a.earlier n 0)
  have hs := (a.valid n).past.peel _ ht _ hx
  exact hn rfl (a.valid n).record (ht.le.trans (a.valid n).level) hx (PointCut.shrink hs hK) D

end Journey
end PointCut.Look
end Critical.Shield.Method
