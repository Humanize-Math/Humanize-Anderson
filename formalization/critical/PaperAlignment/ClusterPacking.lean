import PaperAlignment.ClusterPack
import PaperAlignment.ClusterLevels

/-! The fixed-radius packing argument still applies when the observation
radius is exponential. The exponent is one eighth of the activation rate. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 95000

variable {β N τ H : ℝ} {s : Setup β}
namespace Cloud
def extent (β N : ℝ) := Real.exp (β/8*N)

theorem packing_exponential (s : Setup β) (H : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ N in atTop, ∀ {τ : ℝ} (r : Mesh s N τ),
      (r.k:ℝ)*(Real.exp (5*N)*(((5*extent β N)^4)^k*Real.exp (-β*N)^k)) ≤
        Real.exp (-H*N) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((|H|+6)/(β/2))
  have hβ : 0 < β := s.beta
  have hh : |H|+6 ≤ β/2*k := by rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp hk).le
  let L := |s.loss.K| * (5^4)^k
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) 1 zero_lt_one).const_mul L
  rw [mul_zero] at ht
  refine ⟨k,by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk),?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (0:ℝ)]
    with N he hn
  intro τ r
  rw [Real.rpow_one] at he
  have hc : (r.k:ℝ) ≤ |s.loss.K| * N :=
    r.count.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hn)
  have heq : ((5*extent β N)^4)^k*Real.exp (-β*N)^k =
      (5^4)^k * Real.exp (-(β/2*k)*N) := by
    unfold extent
    rw [mul_pow,mul_pow, mul_assoc,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
      ← Real.exp_add]
    push_cast
    congr 2
    ring
  have hs : Real.exp (5*N+ (-(β/2*k)*N)) ≤ Real.exp (-(1:ℝ)*N + -H*N) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hh hn,
      mul_le_mul_of_nonneg_right (le_abs_self H) hn])
  rw [heq]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  calc
    _ = L*N*Real.exp (5*N+ (-(β/2*k)*N)) := by unfold L; rw [Real.exp_add]; ring
    _ ≤ L*N*Real.exp (-(1:ℝ)*N + -H*N) :=
      mul_le_mul_of_nonneg_left hs (by unfold L; positivity)
    _ ≤ Real.exp (-H*N) := by
      rw [Real.exp_add,← mul_assoc, mul_assoc L]
      exact mul_le_of_le_one_left (Real.exp_pos _).le he.le

def DenseBound {Z : Type} (r : Mesh s N τ) (Y : ∀ j, Fin (r.tiles j).n → Set Z)
    (K : ℝ) (z : Z) :=
  ∀ j < r.k, (r.tiles j).localCount (fun i => z ∈ Y j i) (extent β N) K

end Cloud

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {L B γ κ : ℝ} {q : Plan β}
  (m : Method q.setup)
theorem dense_rare (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (H : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := physical W φ m L B N i c x hG hn r
      p.Origin W φ L B →
      (∀ j < r.k, p.trusted (supply P) j) →
      i.length = N → |x| ≤ 2*β/1000 →
      (supply P).real {z | ¬ Cloud.DenseBound r
        (m.active W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn) K z} ≤
        Real.exp (-H*N) := by
  obtain ⟨U,hU,h⟩ := m.stability_origin W φ prof hl hb
  obtain ⟨k,hk,hprice⟩ := Cloud.packing_exponential q.setup H
  let K := 4*U + m.separation φ L B
  have hK : 0 < K := add_pos (by positivity) (m.separation_pos φ L B)
  refine ⟨(k:ℝ)*(2*(K+1)+1)^4,by positivity,?_⟩
  filter_upwards [h,hprice,eventually_ge_atTop (0:ℝ)] with N hN hcost h₁
  intro i c x G hG hn r p hp ht hi hx
  let a := matrixHeat G hG
  let d := matrixKinetic G hG
  let Y := m.active W φ i r B c d a hn
  let D := Cloud.extent β N
  let T := (k:ℝ)*(2*(K+1)+1)^4
  let E (j : ℕ) := {z | ¬ (r.tiles j).localCount (fun u => z ∈ Y j u) D T}
  have hw := hN hG hn r hp
  have hsub : {z | ¬ Cloud.DenseBound r Y T z} ⊆ ⋃ j ∈ Finset.range r.k, E j := by
    intro z hz
    refine Classical.byContradiction fun he => hz ?_
    intro j hj
    exact Classical.byContradiction fun h => he (Set.mem_iUnion₂.mpr
      ⟨j,Finset.mem_range.mpr hj,h⟩)
  have hcount (j) (hj : j < r.k) : ((r.tiles j).n:ℝ) ≤ Real.exp (5*N) := by
    have hc := cell_count r j hj hl hb hi.ge h₁ hp.start.offset q.setup.short
    rwa [hi] at hc
  have cost (j) (hj : j < r.k) :
      (supply P).real (E j) ≤ Real.exp (5*N)*(((5*D)^4)^k*Real.exp (-β*N)^k) := by
    let w := Real.sqrt (r.t (j+1))
    have hw' : 0 < w := Real.sqrt_pos.mpr (r.pos _)
    have hu : w ≤ 1 := Real.sqrt_le_one.mpr (r.unit _ hj)
    let y (u : Fin (r.tiles j).n) := (r.tiles j).center u
    let F (u : Fin (r.tiles j).n) := m.major W φ i r B c d a hn j (y u) (U*w)
    have hs (u) : Y j u ⊆ F u :=
      m.active_major W φ i r B c d a hn j u (mul_pos hU hw') (hw j hj _)
    have hf (u) : (supply P).real (F u) ≤ Real.exp (-β*N) := by
      have hh : F u ⊆ (p.site j u).relaxed :=
        m.major_loose W φ i r B c d a hn j (mul_pos hU hw') (hw j hj _)
      exact ((measureReal_mono hh).trans (ht j hj u)).trans
        (deviation_small r j hj hl hb hp.start.high hp.start.offset hx)
    have hind (t : Fin k → Fin (r.tiles j).n)
        (hd : Pairwise fun i l => K*w < dist (y (t i)) (y (t l))) :
        iIndepSet (fun l => F (t l)) (supply P) := by
      refine major_family W φ i m r B c d a hn j hj (fun l => y (t l)) (mul_pos hU hw') ?_
      intro l l' hne
      refine lt_of_le_of_lt ?_ (hd hne)
      have hh := m.separation_bound φ i r hl hb le_rfl j hj
      have h₀ := m.cellRadius_pos r zero_lt_one j
      unfold K w
      linarith only [hh,h₀]
    have hd : 1 ≤ D :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by have := q.beta; positivity) h₁)
    exact (Cloud.local_price (r.tiles j) _ F hw' hu hK.le (Real.exp_pos _).le hs hf k hind hd).trans
      (mul_le_mul_of_nonneg_right (hcount j hj) (by positivity))
  refine (measureReal_mono hsub).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun j hj => cost j (Finset.mem_range.mp hj))).trans ?_))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact hcost r

end Critical.Shield.Method
