import Critical.JointHighLag

/-! A bounded number of recent insertions has bounded total norm at
the earliest of the chosen radii. All of them annihilate a common
spatial cutoff on a path missing the excluded alarms. -/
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

variable {ω : ℕ → Space Ω} {R : Point.High.Inverse} {d : ℕ} {h : EuclideanRealL2}

def added (b : Look Ω m) (d : ℕ) (z : Space Ω) :=
  (b.a.pre b.j).V z - (b.a.pre (b.prev d)).V z

theorem Valid.increment (h : b.Valid W φ L B J rates e K)
    (z : Space Ω) {j : ℕ} (hj : j < b.j) :
    ‖(b.a.pre (j+1)).V z - (b.a.pre j).V z‖ ≤ 4*q.setup.M/b.a.r.t (j+1) := by
  have hh := hj.trans_le h.level
  obtain ⟨N,i,c,x,G,hG,hn,r,fit,start,hp,hm,_,he⟩ := h.record.origin
  rw [he] at hh ⊢
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (m.rule W r a ⌊i.length⌋₊).flow r hn d
  let run := f.run d z hp (start.clipped hm _ _) start.good
    (m.geometry W r hG hn d fit rfl (seed_commutes φ (Seed.copy W 0) B i c _) z)
  change ‖(f.layer d (j+1)).start.V z - (f.layer d j).start.V z‖ ≤ _
  rw [Flow.next,CutLayer.sample,add_sub_cancel_left]
  exact run.increment j hh

theorem Valid.added_norm (h : b.Valid W φ L B J rates e K)
    (z : Space Ω) (d : ℕ) :
    b.pastTime d * ‖b.added d z‖ ≤ (↑d+2) * (4*q.setup.M) := by
  let k := b.prev d
  let F (i : ℕ) := (b.a.pre i).V z
  let t := b.pastTime d
  have ht : 0 < t := b.a.r.pos _
  have hx (j : ℕ) (hk : k ≤ j) (hj : j ≤ b.j) :
      t*‖F j-F k‖ ≤ (↑(j-k:ℕ):ℝ)*(4*q.setup.M) := by
    induction j, hk using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have he : t ≤ b.a.r.t (i+1) :=
        b.a.r.increasing (Nat.succ_le_succ hi) (hj.trans h.level)
      have hh : t*‖F (i+1)-F i‖ ≤ 4*q.setup.M :=
        (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
          ((mul_comm _ _).trans_le ((le_div_iff₀ (b.a.r.pos _)).mp (h.increment z hj)))
      have hp := mul_le_mul_of_nonneg_left
        (norm_sub_le_norm_sub_add_norm_sub (F (i+1)) (F i) (F k)) ht.le
      rw [mul_add] at hp
      rw [show i+1-k = (i-k)+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact hp.trans ((add_le_add hh (ih (Nat.le_of_succ_le hj))).trans_eq (add_comm _ _))
  have hk : k ≤ b.j := Nat.sub_le _ _
  refine (hx _ hk le_rfl).trans
    (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) q.setup.nonneg))
  have he : b.j-k ≤ d+2 := by unfold k prev; omega
  exact_mod_cast he

theorem inside_cut (b : Look Ω m) (c : Lens) (u : UnitTorusL2) :
    Inside (b.localizer c u) b.u (Real.exp b.x*c.width) := by
  let w := Real.exp b.x
  have hw := Real.exp_pos b.x
  filter_upwards [HalfMask.point (c.onTorus w b.u) u] with y hy h'
  rw [localizer,hy]
  by_cases hh : c.onTorus w b.u y = 0
  · rw [hh,Complex.ofReal_zero,zero_mul]
  have he := c.extent (c.torus_nonzero b.u w y hh)
  have ht := dist_rareRoughCellProjection_le hw.le b.u 0 (Lens.coord w b.u y)
  have hh' : rareRoughCellProjection w b.u 0 = b.u := by
    rw [rareRoughCellProjection,smul_zero,
      show torusProjection4 1 0 = 0 by ext i; simp [torusProjection4],add_zero]
  rw [hh',Lens.project b.u hw,dist_comm b.u,dist_zero_left] at ht
  exact (h' (ht.trans (mul_le_mul_of_nonneg_left he hw.le))).elim

theorem Valid.added_zero (h : b.Valid W φ L B J rates e K)
    {z : Space Ω} (hz : z ∉ b.alarms) (hn : 2 ≤ b.N^23) (c : Lens) (d : ℕ)
    (ht : Real.exp b.x*c.width + 2*Real.sqrt (b.pastTime d) <
      b.N^23*Real.sqrt (b.pastTime d)) (u : UnitTorusL2) :
    b.added d z (b.localizer c u) = 0 := by
  let k := b.prev d
  have ht' : 0 ≤ b.N^23-2 := sub_nonneg.mpr hn
  let g := b.localizer c u
  have hx (j : ℕ) (hk : k ≤ j) (hj : j ≤ b.j) :
      (b.a.pre j).V z g = (b.a.pre k).V z g := by
    induction j, hk using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have he : b.pastTime d ≤ b.a.r.t (i+1) :=
        b.a.r.increasing (Nat.succ_le_succ hi) (hj.trans h.level)
      refine (h.quiet hz (inside_cut b c u) hj ?_).trans (ih (Nat.le_of_succ_le hj))
      linarith only [ht,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) ht']
  exact sub_eq_zero.mpr (hx _ (Nat.sub_le _ _) le_rfl)

end PointCut.Look
end Critical.Shield.Method
