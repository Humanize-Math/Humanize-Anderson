import Critical.AlarmLoose

/-! A deterministic packing argument and the exact fixed-range
upper event give a bound for the number of activated grid cells,
including cells within a single dependence radius. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter
open scoped ENNReal FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {β M : ℝ} {s : Setup β} {m : Method s} {scope : Course Z m → Prop}
  {v : Visit μ scope}

open Classical

theorem pack {w A : ℝ} (hw : 0 < w) (hu : w ≤ 1) (ha : 0 ≤ A) (c : Seed.Cover w)
    (k : ℕ) (s : Finset (Fin c.n)) (hs : (k:ℝ)*(2*(A+1)+1)^4 < s.card) :
    ∃ h : Fin k → Fin c.n, (∀ i, h i ∈ s) ∧
      Pairwise (fun i j => A*w < dist (c.center (h i)) (c.center (h j))) := by
  induction k generalizing s with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  | succ k ih =>
    let B := (2*(A+1)+1)^4
    have hh : (k:ℝ)*B + B < s.card := by
      rw [Nat.cast_succ,add_mul,one_mul] at hs
      exact hs
    have hB : 0 ≤ B := by unfold B; positivity
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by
      exact_mod_cast (show (0:ℝ) < s.card by exact lt_of_le_of_lt (by positivity) hh))
    let t := s.filter (fun j => A*w < dist (c.center i) (c.center j))
    let u := Finset.univ.filter (fun j =>
      c.center i ∈ Metric.ball (c.center j) ((A+1)*w))
    have hb : (u.card:ℝ) ≤ B := by
      have he := c.overlap hw hu (show 0 < A+1 by positivity) (c.center i)
      simp only [Set.indicator,Finset.sum_boole] at he
      exact he
    have hsub : s ⊆ t ∪ u := by
      intro j hj
      by_cases he : A*w < dist (c.center i) (c.center j)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj,he⟩))
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Metric.mem_ball.mpr (by linarith only [he,hw])⟩))
    have hc : (s.card:ℝ) ≤ (t.card:ℝ)+u.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    obtain ⟨f,hf,hpair⟩ := ih t (by
      change (k:ℝ)*B < t.card
      linarith only [hh,hb,hc])
    refine ⟨Fin.cons i f,?_,?_⟩
    · intro l
      cases l using Fin.cases with
      | zero => exact hi
      | succ l => exact (Finset.mem_filter.mp (hf l)).1
    · intro l j h
      cases l using Fin.cases <;> cases j using Fin.cases
      · exact (h rfl).elim
      · exact (Finset.mem_filter.mp (hf _)).2
      · rw [dist_comm]
        exact (Finset.mem_filter.mp (hf _)).2
      · exact hpair (fun he => h (congrArg Fin.succ he))

structure PackWindow (v : Visit μ scope) where
  j : ℕ
  old : j < v.j
  cells : Finset (Fin (v.p.r.tiles j).n)
  separation : ℝ
  active : Fin (v.p.r.tiles j).n → Set Z
  upper : Fin (v.p.r.tiles j).n → Set Z
  inside : ∀ i, active i ⊆ upper i
  relaxed : ∀ i, upper i ⊆ (v.p.site j i).relaxed
  independent : ∀ k : ℕ, ∀ h : Fin k → cells,
    Pairwise (fun i l => separation < dist ((v.p.r.tiles j).center (h i))
      ((v.p.r.tiles j).center (h l))) → iIndepSet (fun i => upper (h i)) μ

namespace PackWindow
variable (w : PackWindow v)

def many (k : ℕ) : Set Z :=
  {z | ∃ h : Fin k → w.cells,
    Pairwise (fun i l => w.separation < dist ((v.p.r.tiles w.j).center (h i))
      ((v.p.r.tiles w.j).center (h l))) ∧ ∀ i, z ∈ w.active (h i)}

theorem estimate (hprev : v.Trusted) (hv : Regular v.p) (k : ℕ) :
    μ.real (w.many k) ≤ (w.cells.card:ℝ)^k * Real.exp (-(β/2*k)*v.p.i.length) := by
  let S (h : Fin k → w.cells) := {z |
    Pairwise (fun i l => w.separation < dist ((v.p.r.tiles w.j).center (h i))
      ((v.p.r.tiles w.j).center (h l))) ∧ ∀ i, z ∈ w.active (h i)}
  have hm : w.many k = ⋃ h, S h := by ext; simp only [many,S,Set.mem_setOf_eq,Set.mem_iUnion]
  rw [hm]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hcard : (w.cells.card:ℝ)^k * Real.exp (-(β/2*k)*v.p.i.length) =
      ∑ _h : Fin k → w.cells, Real.exp (-(β/2)*v.p.i.length)^k := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
      nsmul_eq_mul,Nat.cast_pow,← Real.exp_nat_mul]
    congr 2
    ring
  rw [hcard]
  apply Finset.sum_le_sum
  intro h _
  by_cases hp : Pairwise (fun i l => w.separation < dist ((v.p.r.tiles w.j).center (h i))
      ((v.p.r.tiles w.j).center (h l)))
  · have hin : S h ⊆ ⋂ i ∈ (Finset.univ : Finset (Fin k)), w.upper (h i) := by
      intro z hz
      exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun _ => w.inside _ (hz.2 i)
    refine (measureReal_mono hin).trans ?_
    have he := (w.independent k h hp).meas_biInter Finset.univ
    rw [Measure.real,he,ENNReal.toReal_prod]
    refine le_trans (b := ∏ _i : Fin k, Real.exp (-(β/2)*v.p.i.length))
      (Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg) ?_) (by simp)
    intro i _
    have hh := (measure_mono (w.relaxed (h i))).trans (hprev.price hv w.j w.old (h i))
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  · have hs : S h = ∅ := Set.eq_empty_of_subset_empty (fun _ hz => (hp hz.1).elim)
    rw [hs,measureReal_empty]
    positivity

def hits (z : Z) := w.cells.filter (fun i => z ∈ w.active i)

omit [IsFiniteMeasure μ] in
theorem count {A : ℝ} (ha : 0 ≤ A) (hr : w.separation ≤ A*Real.sqrt (v.p.r.t (w.j+1)))
    (k : ℕ) {z : Z} (hz : z ∉ w.many k) :
    ((w.hits z).card:ℝ) ≤ (k:ℝ)*(2*(A+1)+1)^4 := by
  by_contra! h
  have hw := Real.sqrt_pos.mpr (v.p.r.pos (w.j+1))
  have hu : Real.sqrt (v.p.r.t (w.j+1)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,(v.p.r.unit _ ((w.old.trans v.inside))).trans_eq
      (one_pow _).symm⟩
  obtain ⟨f,hf,he⟩ := pack hw hu ha (v.p.r.tiles w.j) k (w.hits z) h
  exact hz ⟨fun i => ⟨f i,(Finset.mem_filter.mp (hf i)).1⟩,
    fun _ _ hh => hr.trans_lt (he hh),fun i => (Finset.mem_filter.mp (hf i)).2⟩

end PackWindow

variable {b : ℕ → Visit μ scope}

theorem pack_sparse (hp : ∀ n, (b n).Trusted) (hr : ∀ n, Regular (b n).p) (M : ℝ)
    (w : ℕ → ∀ n, PackWindow (b n))
    (h : ∀ t k : ℕ, ∀ᶠ n in atTop, ((w t n).cells.card:ℝ)^k ≤ Real.exp (length b n/2)) :
    ∃ (k : ℕ) (d : Faults b M), ∀ t n, d.bad t n = (w t n).many k := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((rate M + 1)/(β/2))
  have hb : 0 < β := s.beta
  have he : rate M + 1/2 < β/2*k - 1/2 := by
    linarith only [(div_lt_iff₀ (by positivity : 0 < β/2)).mp hk]
  refine ⟨k,⟨fun t n => (w t n).many k,?_⟩,fun _ _ => rfl⟩
  intro t
  refine ⟨β/2*k-1/2, by linarith only [he], ?_⟩
  filter_upwards [h t k] with n hn
  rw [← ofReal_measureReal (μ := μ) (s := (w t n).many k) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  refine ((w t n).estimate (hp n) (hr n) k).trans ?_
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  unfold length
  congr 1
  ring

end Critical.Shield.Alarm

