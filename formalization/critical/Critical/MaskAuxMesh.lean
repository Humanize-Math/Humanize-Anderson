import Critical.MaskAux
import Critical.MaskSwitch
import Critical.SeedMesh

/-!
# Simultaneous control of the auxiliary fields on a physical mesh

The exceptional event is measured before adjoining the independent
constant mode. Pulling it back to the full space preserves its probability.
The floor of the physical length is common to all layers on this mesh.
-/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Filter Seed ProbabilityTheory
open scoped FixedMass ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ L B : ℝ}

section
variable {s : Setup β} (r : Mesh s N τ) (n : ℝ)

def auxBad : Set (ℕ → Ω) :=
  ⋃ j : Fin r.k, {x | 1/16 < ‖aux φ W j n (Real.sqrt (r.t (j+1))) x‖}

def auxClip : Set ((ℕ → Ω) × ℝ) := Prod.fst ⁻¹' auxBad φ W r n

theorem auxBad_measurable : MeasurableSet (auxBad φ W r n) := by
  letI : MeasurableSpace C(UnitTorus, ℝ) := borel _
  letI : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
  exact MeasurableSet.iUnion fun j =>
    measurableSet_lt measurable_const (aux_measurable φ W j n _).norm

theorem auxClip_measurable : MeasurableSet (auxClip φ W r n) :=
  (auxBad_measurable φ W r n).preimage measurable_fst

theorem auxClip_probability :
    (normalProduct (product P) : Measure ((ℕ → Ω) × ℝ)).real (auxClip φ W r n) =
      (product P : Measure (ℕ → Ω)).real (auxBad φ W r n) := by
  have h : MeasurePreserving Prod.fst (normalProduct (product P) : Measure ((ℕ → Ω) × ℝ))
      (product P : Measure (ℕ → Ω)) := by
    refine ⟨measurable_fst, ?_⟩
    change ((product P : Measure (ℕ → Ω)).prod (gaussianReal 0 1)).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact h.measureReal_preimage (auxBad_measurable φ W r n).nullMeasurableSet

theorem aux_clear {x : ℕ → Ω} (hx : x ∉ auxBad φ W r n)
    (j : ℕ) (hj : j < r.k) (z : UnitTorus) :
    j₀ (aux φ W j n (Real.sqrt (r.t (j+1))) x z) =
      aux φ W j n (Real.sqrt (r.t (j+1))) x z := by
  have h : ‖aux φ W j n (Real.sqrt (r.t (j+1))) x‖ ≤ 1/16 :=
    le_of_not_gt fun h => hx (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
  apply j₀_small
  rw [← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm _ z).trans h

theorem aux_clip_clear {x : (ℕ → Ω) × ℝ} (hx : x ∉ auxClip φ W r n) :
    ∀ j < r.k, ∀ z : UnitTorus, j₀ (aux φ W j n (Real.sqrt (r.t (j+1))) x.1 z) =
      aux φ W j n (Real.sqrt (r.t (j+1))) x.1 z :=
  aux_clear φ W r n (x := x.1) hx

end

private theorem radius_range {s : Setup β} {i : Cutoff} (r : Mesh s N (micro L B i))
    (hl : 0 ≤ L) (hb : 0 < B) (hN : 8*(L+B+1)+2 ≤ N)
    (hi : i.length ≤ 2*N) (j : ℕ) (hj : j < r.k) :
    Real.exp (-3*N) ≤ Real.sqrt (r.t (j+1)) ∧ Real.sqrt (r.t (j+1)) ≤ Real.exp (-β*N) := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq, ← Real.exp_add, show -3*N + -3*N = -6*N by ring]
    exact (micro_bottom hl hb hN hi).trans (r.first _ hj)
  · refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
    rw [sq, ← Real.exp_add, show -β*N + -β*N = -2*β*N by ring]
    exact r.last _ hj

private theorem square_margin {c N n K : ℝ} (hc : 0 < c) (hN : 2 ≤ N)
    (hn : N ≤ n) (hK : 4*K/c ≤ N) : K*N ≤ c*(⌊n⌋₊:ℝ)^2 := by
  have h₀ : 0 ≤ N := by linarith only [hN]
  have h : N/2 ≤ (⌊n⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one n, hn, hN]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hK) h₀,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hc.le]

theorem aux_mesh_tail_sq (s : Setup β) (hl : 0 ≤ L) (hb : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      ∀ r : Mesh s N (micro L B i),
        (product P : Measure (ℕ → Ω)).real (auxBad φ W r ⌊i.length⌋₊) ≤
          Real.exp (-c*(⌊i.length⌋₊:ℝ)^2) ∧
        (normalProduct (product P) : Measure ((ℕ → Ω) × ℝ)).real
          (auxClip φ W r ⌊i.length⌋₊) ≤ Real.exp (-c*(⌊i.length⌋₊:ℝ)^2) := by
  obtain ⟨c,hc,ht⟩ := aux_tail_sq φ W s.beta (show (0:ℝ) < 1/16 by norm_num)
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [ht, s.loss.ready s.beta, eventually_ge_atTop (8*(L+B+1)+2),
    eventually_ge_atTop (4*1/(c/2))] with N h hgood hN he
  intro i hi hi' r
  rw [auxClip_probability, and_self]
  let n : ℝ := ⌊i.length⌋₊
  have htail (j : Fin r.k) :
      (product P : Measure (ℕ → Ω)).real
        {x | 1/16 < ‖aux φ W j n (Real.sqrt (r.t (j+1))) x‖} ≤ Real.exp (-c*n^2) := by
    obtain ⟨h₁,h₂⟩ := radius_range r hl hb hN hi' j j.isLt
    exact h i hi hi' j _ h₁ h₂
  have hk : (r.k:ℝ) ≤ Real.exp N := by
    refine r.count.trans ?_
    rw [← div_le_one (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
    exact hgood.2.2.2
  have hm := square_margin (half_pos hc) (by linarith only [hgood.2.1] : 2 ≤ N) hi he
  unfold auxBad
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => htail j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold n
  linarith only [hm]

theorem aux_mesh_tail (s : Setup β) (hl : 0 ≤ L) (hb : 0 < B) (K : ℝ) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      ∀ r : Mesh s N (micro L B i),
        (product P : Measure (ℕ → Ω)).real (auxBad φ W r ⌊i.length⌋₊) ≤ Real.exp (-K*N) ∧
        (normalProduct (product P) : Measure ((ℕ → Ω) × ℝ)).real
          (auxClip φ W r ⌊i.length⌋₊) ≤ Real.exp (-K*N) := by
  obtain ⟨c,hc,ht⟩ := aux_mesh_tail_sq φ W s hl hb
  filter_upwards [ht, eventually_ge_atTop 2, eventually_ge_atTop (4*K/c)] with N h hN he
  intro i hi hi' r
  have hh : Real.exp (-c*(⌊i.length⌋₊:ℝ)^2) ≤ Real.exp (-K*N) := by
    rw [Real.exp_le_exp]
    linarith only [square_margin hc hN hi he]
  exact ⟨(h i hi hi' r).1.trans hh, (h i hi hi' r).2.trans hh⟩

end Critical.Shield
