import Critical.RingsRayPower

/-! A finite accuracy for the local variational infimum suffices for
all the cells. This avoids any compactness hypothesis on minimizers. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsRaySparseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

open Method Classical
open scoped ContinuousMap
variable {β N L K τ R : ℝ} {g : Setup β}
    (i : Cutoff) (b : Mesh g N (micro L B i)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (F G : ℕ → C(UnitTorus,ℝ)) (l : ℕ) {J p k : ℕ}

theorem Patch.from_counts_small (hd : R < D*Real.sqrt (b.t (l+1)))
    (hf : (b.tiles l).localCount (markedCell b F l) D K)
    (hg : (b.tiles l).localCount (markedCell b G l) D K) :
    ∃ p : Patch R (2*K), p.I.card ≤ (b.tiles l).n ∧ activeUnion F G l ⊆ p.over (Real.sqrt (b.t (l+1))) := by
  let c := b.tiles l
  let I := Finset.univ.filter (fun j => markedCell b F l j ∨ markedCell b G l j)
  have ht (x : UnitTorus) : ((I.filter (fun j => x ∈ Metric.closedBall (c.center j) R)).card:ℝ)
      ≤ 2*K := by
    let r := D*Real.sqrt (b.t (l+1))
    have hh : I.filter (fun j => x ∈ Metric.closedBall (c.center j) R) ⊆
        c.litNear (markedCell b F l) x r ∪ c.litNear (markedCell b G l) x r := by
      intro j hj
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hj
      have he := (Metric.mem_closedBall.mp h').trans_lt hd
      rw [Finset.mem_union,c.litNear_iff,c.litNear_iff]
      exact ((Finset.mem_filter.mp h).2).imp (fun a => ⟨he,a⟩) (fun a => ⟨he,a⟩)
    refine (Nat.cast_le.mpr ((Finset.card_le_card hh).trans (Finset.card_union_le _ _))).trans ?_
    rw [Nat.cast_add,two_mul]
    exact add_le_add (hf x) (hg x)
  refine ⟨⟨_,I,c.center,ht⟩,?_,?_⟩
  · exact (Finset.card_le_univ I).trans_eq (Fintype.card_fin _)
  intro x hx
  refine mem_iUnion₂.mpr ⟨c.label x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,c.near x⟩
  exact Or.imp (fun h => ⟨x,rfl,h⟩) (fun h => ⟨x,rfl,h⟩) hx

def tolerance (r : Mesh g N τ) (k : ℕ) := (1+∑ j ∈ Finset.range k, ((r.tiles j).n:ℝ))⁻¹

theorem tolerance_pos (r : Mesh g N τ) (k : ℕ) : 0 < tolerance r k := by
  unfold tolerance
  positivity

theorem tolerance_card (r : Mesh g N τ) (k l : ℕ) (hl : l < k) :
    ((r.tiles l).n:ℝ)*tolerance r k ≤ 1 := by
  rw [tolerance,← div_eq_mul_inv,div_le_one (by positivity)]
  exact le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (f:=fun i => ((r.tiles i).n:ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hl))

def RaySparse (i : Cutoff) (b : Mesh g N (micro L B i)) (hn : 0 < n)
    (a : RealAxis.HeatSymbol) (F G : ℕ → C(UnitTorus,ℝ)) (D E : ℝ) (k : ℕ)
    (A : Hamiltonian) (r : ℝ) : Prop :=
  ∀ y (u : UnitTorusDomain) (ε : ℝ), 0 ≤ ε → ε ≤ tolerance b k →
    Low a A (b.t (k+1)) (10*g.δ) ε (testing r y) u →
    ∀ l < k, D*b.t (l+1) < b.t (k+1) →
      charge F G l (smoothAt b hn l (u:UnitTorusL2)) ≤ E*‖(u:UnitTorusL2)‖^2

theorem ray_sparse (a : RealAxis.HeatSymbol) (r : ℝ)
    (h : Wide g J p K N) (hi : N ≤ i.length) (hk : k < b.k)
    (hf : uncrowded b F (i.length^(packingPower J p+1)) K)
    (hg : uncrowded b G (i.length^(packingPower J p+1)) K)
    (d : Layered A g.M ⌊i.length⌋₊ k)
    (hpre : ∀ {τ : ℝ}, 0 < τ → τ ≤ b.t (k+1) → Screen.Lower a (Screen.form A) τ (10*g.δ))
    (v : Alarm.Stage a A (b.t (k+1)) (10*g.δ)) :
    RaySparse i b hn a F G (spread i J p) (Ladder.leakage N (2*J)) k A r := by
  obtain ⟨α,P,hα,hP,h₀,hp,hN,hpower⟩ := h.2
  have hn' : 0 < N := by linarith only [hN]
  have hL := hN.trans hi
  have hL' := i.length_pos
  have hstep : (k:ℝ) ≤ 2*|g.loss.K| *(⌊i.length⌋₊:ℝ) := by
    have hh : N ≤ 2*(⌊i.length⌋₊:ℝ) := by linarith only [hi,hN,Nat.lt_floor_add_one i.length]
    exact ((Nat.cast_le.mpr hk.le).trans b.count).trans
      ((mul_le_mul (le_abs_self _) hh hn'.le (abs_nonneg _)).trans_eq (by ring))
  have ht : b.t (k+1) ≤ 1 := (b.last _ hk).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) g.beta.le) hn'.le))

  intro y u ε hε he hu l hl hlt
  let t := b.t (k+1)
  let E := Ladder.leakage N (2*J)
  let w := Real.sqrt (b.t (l+1))
  have hw' : 0 < w := Real.sqrt_pos.mpr (b.pos _)
  let D := i.length^packingPower J p
  have hD : 2 ≤ D := (radius J p hL).1
  have hr : D*w ≤ Real.sqrt t := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (b.pos _).le]
    exact hlt.le
  have hu' := (radius J p hL).2
  obtain ⟨a',hna,ha⟩ := Patch.from_counts_small i b F G l
    (show D*w < (D+1)*w by linarith only [hw'])
    (uncrowded.local b F hf hu' (show l+1 < b.k from lt_of_le_of_lt hl hk))
    (uncrowded.local b G hg hu' (show l+1 < b.k by omega))
  have htolerance : (a'.I.card:ℝ)*ε ≤ 1 :=
    (mul_le_mul (Nat.cast_le.mpr hna) he hε (Nat.cast_nonneg _)).trans (tolerance_card b k l hl)
  have hcost : a'.total u (2*w) ≤ E/4*‖(u:UnitTorusL2)‖^2 := by
    have h₁ := hpower i.length hi hstep ht (by positivity : 0 < 2*w)
      (mul_le_mul_of_nonneg_right hD hw'.le) hr d hpre v a' hu htolerance
    refine h₁.trans ?_
    rw [mul_right_comm _ _ ((_ / _) ^ α)]
    exact mul_le_mul_of_nonneg_right (budget hL hP (h₀.trans hi)
      (Nat.floor_le hL'.le) hn' hi hw' hα hp) (sq_nonneg _)

  have hE : 0 ≤ E := by unfold E Ladder.leakage; positivity
  exact ((a'.smoothed i b hn F G l ha u).trans hcost).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hE]) (sq_nonneg _))

end Critical.Shield.Rings
