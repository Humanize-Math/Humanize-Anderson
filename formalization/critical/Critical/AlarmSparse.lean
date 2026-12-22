import Critical.AlarmFaults

/-! A selected sample cannot have arbitrarily many well-separated
activated cells in a fixed earlier window. The independent majorants
are confined to the already-controlled relaxed triggers. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter
open scoped ENNReal FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {β M : ℝ} {s : Setup β} {m : Method s} {scope : Course Z m → Prop}
  {v : Visit μ scope}

structure EarlierWindow (v : Visit μ scope) where
  j : ℕ
  old : j < v.j
  cells : Finset (Fin (v.p.r.tiles j).n)
  separation : ℝ
  active : Fin (v.p.r.tiles j).n → Set Z
  upper : Fin (v.p.r.tiles j).n → Set Z
  inside : ∀ i, active i ⊆ upper i
  relaxed : ∀ i, upper i ⊆ (v.p.site j i).event
  independent : ∀ k : ℕ, ∀ h : Fin k → cells,
    Pairwise (fun i l => separation < dist ((v.p.r.tiles j).center (h i))
      ((v.p.r.tiles j).center (h l))) → iIndepSet (fun i => upper (h i)) μ

namespace EarlierWindow
variable (w : EarlierWindow v)

def many (k : ℕ) : Set Z :=
  {z | ∃ h : Fin k → w.cells,
    Pairwise (fun i l => w.separation < dist ((v.p.r.tiles w.j).center (h i))
      ((v.p.r.tiles w.j).center (h l))) ∧ ∀ i, z ∈ w.active (h i)}

theorem estimate (hv : Regular v.p) (k : ℕ) :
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
    have hh := (measure_mono (w.relaxed (h i))).trans (v.prior_cost hv w.j w.old (h i))
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  · have hs : S h = ∅ := Set.eq_empty_of_subset_empty (fun _ hz => (hp hz.1).elim)
    rw [hs,measureReal_empty]
    positivity

end EarlierWindow


variable {b : ℕ → Visit μ scope}

theorem sparse (hr : ∀ n, Regular (b n).p) (M : ℝ)
    (w : ℕ → ∀ n, EarlierWindow (b n))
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
  refine ((w t n).estimate (hr n) k).trans ?_
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  unfold length
  congr 1
  ring


theorem price_polynomial {L : ℕ → ℝ} {a : ℕ → ℕ} (hl : Tendsto L atTop atTop)
    {C : ℝ} {p : ℕ} (h : ∀ᶠ n in atTop, (a n : ℝ) ≤ C * L n ^ p) (k : ℕ) :
    ∀ᶠ n in atTop, (a n:ℝ)^k ≤ Real.exp (L n/2) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(p*k))
    (1/2) (by norm_num)).comp hl).const_mul (C^k)
  rw [mul_zero] at ht
  filter_upwards [h,ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hm
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hn k).trans ?_
  simp only [Function.comp_apply, Real.rpow_natCast] at hm
  rw [mul_pow,← pow_mul]
  have hh : -(1/2)*L n = -(L n/2) := by ring
  rw [hh,Real.exp_neg,← mul_assoc,← div_eq_mul_inv] at hm
  exact ((div_lt_one (Real.exp_pos _)).mp hm).le


end Critical.Shield.Alarm

