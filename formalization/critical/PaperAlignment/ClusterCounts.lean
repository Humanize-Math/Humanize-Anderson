import PaperAlignment.ClusterPacking

/-! The three counts in the cluster lemma. The factor 4 in front of
a radius allows cells meeting the box, including its boundary. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 95000

variable {β N τ H : ℝ} {s : Setup β}
open Classical
namespace Cloud
variable {Z : Type} {r : Mesh s N τ} {Y : ∀ j, Fin (r.tiles j).n → Set Z}
  {K : ℝ} {J : ℕ} {z : Z}

/-- Count labelled cells, with one summand per scheduled level. -/
def TotalCount (r : Mesh s N τ) (Y : ∀ j, Fin (r.tiles j).n → Set Z)
    (d : ℕ) (K : ℝ) (z : Z) :=
  ∀ x : UnitTorus, ∀ b : ℝ, 0 < b →
    ∑ j ∈ (Finset.range r.k).filter (fun j =>
        b/(N^d) ≤ Real.sqrt (r.t (j+1)) ∧ Real.sqrt (r.t (j+1)) ≤ N^d*b),
      (((r.tiles j).litNear (fun u => z ∈ Y j u) x (4*N^d*b)).card:ℝ) ≤ K

def AllRadii (r : Mesh s N τ) (Y : ∀ j, Fin (r.tiles j).n → Set Z)
    (C c : ℝ) (z : Z) :=
  ∀ j < r.k, ∀ x : UnitTorus, ∀ b : ℝ, Real.sqrt (r.t (j+1)) ≤ b →
    (((r.tiles j).litNear (fun u => z ∈ Y j u) x (4*b)).card:ℝ) ≤
      C*(1+(b/Real.sqrt (r.t (j+1)))^4 * Real.exp (-c*N))

theorem totals (hK : 0 ≤ K) (hn : 4 ≤ N) (d : ℕ)
    (hd : N^(2*d+2) ≤ extent β N)
    (h : PointCount r Y (N^(2*d+2)-2) J z)
    (he : DenseBound r Y K z) : TotalCount r Y d (J*K) z := by
  intro x b hb
  obtain ⟨t,ht,ht'⟩ := h x
  have hn' : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn'
  let I := (Finset.range r.k).filter (fun j =>
        b/(N^d) ≤ Real.sqrt (r.t (j+1)) ∧ Real.sqrt (r.t (j+1)) ≤ N^d*b)
  let F (j : ℕ) := (r.tiles j).litNear (fun u => z ∈ Y j u) x (4*N^d*b)
  have hc : ∀ j ∈ I, ((F j).card:ℝ) ≤ if j ∈ t then K else 0 := by
    intro j hj
    obtain ⟨hj',hb',_⟩ := Finset.mem_filter.mp hj
    have hjk := Finset.mem_range.mp hj'
    have hw := Real.sqrt_pos.mpr (r.pos (j+1))
    have hr : 4*N^d*b ≤ (N^(2*d+2)-2)*Real.sqrt (r.t (j+1)) := by
      have hh := (div_le_iff₀ (by positivity)).mp hb'
      have h₀ : 4*N^d*N^d ≤ N^(2*d+2)-2 := by
        rw [pow_add,mul_comm 2 d,pow_mul]
        have h₁ : 16 ≤ N^2 := by nlinarith only [hn]
        nlinarith only [one_le_pow₀ (n:=d) hn',
          mul_le_mul_of_nonneg_left h₁ (sq_nonneg (N^d))]
      exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*N^d by positivity)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h₀ hw.le))
    by_cases hmem : j ∈ t
    · rw [if_pos hmem]
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (he j hjk x)
      intro u hu
      obtain ⟨hu',hz⟩ := ((r.tiles j).litNear_iff _ _ _ _).mp hu
      exact ((r.tiles j).litNear_iff _ _ _ _).mpr
        ⟨hu'.trans_le (hr.trans (mul_le_mul_of_nonneg_right (by linarith only [hd]) hw.le)),hz⟩
    rw [if_neg hmem]
    have h₀ : F j = ∅ := by
      ext u
      refine iff_of_false ?_ (by simp)
      intro hu
      obtain ⟨hu',hz⟩ := ((r.tiles j).litNear_iff _ _ _ _).mp hu
      exact hmem (ht' j hjk u (hu'.le.trans hr) hz)
    simp [h₀]
  refine (Finset.sum_le_sum hc).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card ?_).trans ht)) hK
  exact fun _ hj => (Finset.mem_filter.mp hj).2

theorem extent_small (hβ : 0 < β) :
    ∀ᶠ N in atTop, extent β N * Real.exp (-β*N) ≤ 1/2 := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) (β-β/8)
    (by linarith only [hβ])
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with N he
  rw [Real.rpow_zero,one_mul] at he
  rw [extent,← Real.exp_add,show β/8*N + -β*N = -(β-β/8)*N by ring]
  exact he.le

theorem all_radii (hK : 0 ≤ K) (hs : extent β N * Real.exp (-β*N) ≤ 1/2)
    (he : DenseBound r Y K z) : AllRadii r Y (8^4*K) (β/2) z := by
  intro j hj x b hb
  let w := Real.sqrt (r.t (j+1))
  let D := extent β N
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hD : 0 < D := Real.exp_pos _
  have hb' : 0 < b := hw.trans_le hb
  have hh : w ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -β*N + -β*N = -2*β*N by ring]
    exact r.last _ hj
  have hu : D*w ≤ 1/2 := (mul_le_mul_of_nonneg_left hh hD.le).trans hs
  have hh' := (r.tiles j).inflating _ hw hD hu hK (show 0 < 4*b by positivity) x (he j hj)
  have heq : Real.exp (-(β/2)*N) = (D^4)⁻¹ := by
    unfold D extent
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    push_cast
    congr 1
    ring
  rw [heq]
  refine le_of_mul_le_mul_right (hh'.trans ?_) (show 0 < (2*(D*w))^4 by positivity)
  have hm : 2*(D*w+4*b) ≤ 4*(D*w) ∨ 2*(D*w+4*b) ≤ 16*b := by
    rcases le_total (4*b) (D*w) with h|h
    · exact Or.inl (by linarith only [h])
    exact Or.inr (by linarith only [h])
  have hg : K*(2*(D*w+4*b))^4 ≤ K*((8*(2*(D*w)))^4+(16*b)^4) := by
    apply mul_le_mul_of_nonneg_left _ hK
    rcases hm with hm|hm
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity)
        (by linarith only [hm,mul_pos hD hw]) 4) (by positivity)
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hm 4)
  refine hg.trans_eq ?_
  change _ = 8^4*K*(1+(b/w)^4*(D^4)⁻¹)*(2*(D*w))^4
  field_simp
  ring

end Cloud
end Critical.Shield.Method
