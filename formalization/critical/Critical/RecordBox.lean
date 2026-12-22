import Critical.RecordField
import Critical.Dyadic

/-! Compact coordinates for the recorded physical point and its scalar
readout. Every cutoff at a given dyadic length uses the same parameter
space, including when either of the two normalization scales is zero. -/
noncomputable section
namespace Critical.Record
open FixedMass Modes TopologicalSpace
set_option maxHeartbeats 850000

/-- The upper triangle indexes exactly ten independent coordinates. -/
abbrev Upper := {p : Fin 4 × Fin 4 // p.1 ≤ p.2}

abbrev Box := Set.Icc (-1:ℝ) 1 × Set.Icc (-1:ℝ) 1 ×
  Set.Icc Real.pi (2*Real.pi) × (Upper → Set.Icc (-(1/8):ℝ) (1/8))

namespace Box

theorem compact : CompactSpace Box := inferInstance
theorem firstCountable : FirstCountableTopology Box := inferInstance

def origin : Box :=
  ⟨⟨0,by norm_num⟩,⟨0,by norm_num⟩,
    ⟨Real.pi,le_rfl,by linarith only [Real.pi_pos]⟩,fun _ => ⟨0,by norm_num⟩⟩

private def sorted (i j : Fin 4) : Upper := ⟨(min i j,max i j),min_le_max⟩

private theorem sorted_comm (i j : Fin 4) : sorted i j = sorted j i := by
  apply Subtype.ext
  exact Prod.ext (min_comm _ _) (max_comm _ _)

def matrix (z : Box) : KineticMatrix :=
  Matrix.of fun i j => (1:KineticMatrix) i j + (z.2.2.2 (sorted i j):ℝ)

theorem symm (z : Box) (i j : Fin 4) : z.matrix i j = z.matrix j i := by
  simp only [matrix,Matrix.of_apply,Matrix.one_apply,sorted_comm i j,eq_comm (a := i) (b := j)]

theorem cube (z : Box) : matrixCube z.matrix (1/8) := by
  intro i j
  rw [matrix,Matrix.of_apply,add_sub_cancel_left]
  exact abs_le.mpr (z.2.2.2 (sorted i j)).property

def cutoff (z : Box) (j : ℕ) : Cutoff where
  ε := Real.exp (-scale j)
  strength := z.2.2.1
  positive := Real.exp_pos _
  small := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (scale_pos j))
  coupling_pos := Real.pi_pos.trans_le z.2.2.1.property.1

theorem length (z : Box) (j : ℕ) : (z.cutoff j).length = scale j := by
  change Real.log (1 / Real.exp (-scale j)) = _
  rw [Real.exp_neg,one_div,inv_inv,Real.log_exp]

theorem corridor (z : Box) (j : ℕ) : Corridor (scale j) (z.cutoff j) := by
  have hp := (z.cutoff j).coupling_pos
  have hl : Real.pi ≤ (z.cutoff j).strength := z.2.2.1.property.1
  have hu : (z.cutoff j).strength ≤ 2*Real.pi := z.2.2.1.property.2
  refine ⟨z.length j,?_,?_⟩
  · rw [Cutoff.y,z.length,le_div_iff₀ (sq_pos_of_pos hp)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 2) (scale_pos j).le]
  · rw [Cutoff.y,z.length,div_le_iff₀ (sq_pos_of_pos hp)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le hl 2) (scale_pos j).le]

def point (z : Box) (j : ℕ) (L : ℝ) (hL : 0 ≤ L) : Point (scale j) L where
  i := z.cutoff j
  c := (z.1:ℝ) * (L * Real.exp (2*scale j))
  G := z.matrix
  symm := z.symm
  cube i k _ := z.cube i k
  size := z.corridor j
  mass := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ L * Real.exp (2*scale j) by positivity)]
    exact mul_le_of_le_one_left (by positivity) (abs_le.mpr z.1.property)

def reading (z : Box) (M : ℝ) : ℝ := (z.2.1:ℝ) * M

theorem reading_bound (z : Box) {M : ℝ} (hM : 0 ≤ M) : |z.reading M| ≤ M := by
  rw [reading,abs_mul,abs_of_nonneg hM]
  exact mul_le_of_le_one_left hM (abs_le.mpr z.2.1.property)

@[simp] theorem point_ε (z : Box) (j : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (z.point j L hL).i.ε = Real.exp (-scale j) := rfl

theorem continuous_c (j : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    Continuous (fun z : Box => (z.point j L hL).c) := by
  change Continuous (fun z : Box => (z.1:ℝ)*(L * Real.exp (2*scale j)))
  fun_prop

theorem continuous_g (j : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    Continuous (fun z : Box => (z.point j L hL).g) := by
  change Continuous (fun z : Box => (z.2.2.1:ℝ) / Real.sqrt (logCutoff (Real.exp (-scale j))))
  fun_prop

theorem continuous_G (j : ℕ) (L : ℝ) (hL : 0 ≤ L) (i k : Fin 4) :
    Continuous (fun z : Box => (z.point j L hL).G i k) := by
  change Continuous (fun z : Box => (1:KineticMatrix) i k + (z.2.2.2 (sorted i k):ℝ))
  fun_prop

theorem continuous_reading (M : ℝ) : Continuous (fun z : Box => z.reading M) := by
  unfold reading
  fun_prop

private theorem normalize {x A : ℝ} (h : |x| ≤ A) :
    ∃ w : Set.Icc (-1:ℝ) 1, (w:ℝ)*A = x := by
  rcases ((abs_nonneg _).trans h).eq_or_lt with hA | hA
  · refine ⟨⟨0,by norm_num⟩,?_⟩
    have hx : x = 0 := abs_nonpos_iff.mp (h.trans_eq hA.symm)
    simp [hx]
  · refine ⟨⟨x/A,abs_le.mp ?_⟩,div_mul_cancel₀ _ hA.ne'⟩
    rw [abs_div,abs_of_pos hA]
    exact (div_le_one hA).mpr h

private theorem cutoff_eq {a b : Cutoff} (h : a.ε = b.ε) (hg : a.strength = b.strength) :
    a = b := by
  cases a
  cases b
  cases h
  cases hg
  rfl

private theorem point_eq {N L : ℝ} {a b : Point N L} (hi : a.i = b.i)
    (hc : a.c = b.c) (hG : a.G = b.G) : a = b := by
  cases a
  cases b
  cases hi
  cases hc
  cases hG
  rfl

private theorem strength_lower {N : ℝ} {i : Cutoff} (h : Corridor N i) :
    Real.pi ≤ i.strength := by
  have hp : 0 < N := by rw [← h.length]; exact i.length_pos
  have hu := h.upper
  rw [Cutoff.y,h.length,div_le_iff₀ (sq_pos_of_pos i.coupling_pos)] at hu
  apply (sq_le_sq₀ Real.pi_pos.le i.coupling_pos.le).mp
  apply le_of_mul_le_mul_left _ hp
  linarith only [hu]

/-- Surjectivity includes the collapsed mass or readout interval. The
cutoff itself is recovered from its prescribed logarithmic length. -/
theorem represent {j : ℕ} {L M : ℝ} (hL : 0 ≤ L) (p : Point (scale j) L)
    (r : ℝ) (hr : |r| ≤ M) :
    ∃ z : Box, z.point j L hL = p ∧ z.reading M = r := by
  obtain ⟨w,hw⟩ := normalize p.mass
  obtain ⟨v,hv⟩ := normalize hr
  let q : Set.Icc Real.pi (2*Real.pi) := ⟨p.i.strength,strength_lower p.size,p.size.strength⟩
  let H : Upper → Set.Icc (-(1/8):ℝ) (1/8) := fun b =>
    ⟨p.G b.1.1 b.1.2 - (1:KineticMatrix) b.1.1 b.1.2,abs_le.mp (p.cube _ _ b.2)⟩
  let z : Box := (w,v,q,H)
  refine ⟨z,point_eq (cutoff_eq ?_ rfl) hw ?_,hv⟩
  · rw [point_ε]
    refine (congrArg (fun t => Real.exp (-t)) p.size.length.symm).trans ?_
    rw [Real.exp_neg,Cutoff.length,logCutoff,
      Real.exp_log (one_div_pos.mpr p.i.positive),one_div,inv_inv]
  · have hu (i k : Fin 4) (hik : i ≤ k) : z.matrix i k = p.G i k := by
      change (1:KineticMatrix) i k + (p.G (min i k) (max i k) -
        (1:KineticMatrix) (min i k) (max i k)) = _
      rw [min_eq_left hik,max_eq_right hik,add_comm,sub_add_cancel]
    change z.matrix = p.G
    ext i k
    rcases le_total i k with hik | hki
    · exact hu i k hik
    · exact (z.symm i k).trans ((hu k i hki).trans (p.symm k i))

end Box
end Critical.Record
