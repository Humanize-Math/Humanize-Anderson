import Critical.TangentStartTransfer

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartMajorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartMajorTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


/-- A nonnegative measurable upper bound on the sample domain E. Its moment is
taken over the full probability space. No measurability of X is needed. -/
def Major (P : ProbabilityMeasure Ω) (E : Set Ω) (n : ℕ) (X : Ω → ℝ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∃ Y : Ω → ℝ, AEStronglyMeasurable Y (P : Measure Ω) ∧
    eLpNorm Y n (P : Measure Ω) ≤ ENNReal.ofReal A ∧ (∀ z, 0 ≤ Y z) ∧
    ∀ᵐ z ∂(P : Measure Ω).restrict E, X z ≤ Y z

namespace Major
variable {E : Set Ω} {n m : ℕ} {u v : Ω → ℝ}

theorem close {F : Type*} [NormedAddCommGroup F] {f : Ω → F}
    (h : Major P E n (fun z => ‖f z‖) A) :
    eLpNorm f n ((μ).restrict E) ≤ ENNReal.ofReal A := by
  obtain ⟨_,u,_,hu,hp,hx⟩ := h
  refine (eLpNorm_mono_ae ?_).trans ((eLpNorm_mono_measure u Measure.restrict_le_self).trans hu)
  exact hx.mono fun z hz => hz.trans_eq (Real.norm_of_nonneg (hp z)).symm

theorem mono (h : Major P E n u A) (ha : A ≤ B)
    (hu : ∀ᵐ z ∂(μ).restrict E, v z ≤ u z) : Major P E n v B := by
  obtain ⟨hp,Y,hm,hc,hn,he⟩ := h
  exact ⟨hp.trans ha,Y,hm,hc.trans (ENNReal.ofReal_le_ofReal ha),hn,hu.and he |>.mono
    fun _ hz => hz.1.trans hz.2⟩

theorem less (h : Major P E n u A) (ha : A ≤ B) : Major P E n u B :=
  h.mono ha (.of_forall fun _ => le_rfl)

theorem lower (h : Major P E n u A) (hn : m ≤ n) : Major P E m u A := by
  obtain ⟨hp,Y,hm,hc,hy,he⟩ := h
  exact ⟨hp,Y,hm,(eLpNorm_le_eLpNorm_of_exponent_le (Nat.cast_le.mpr hn) hm).trans hc,hy,he⟩

theorem full {F : Type*} [NormedAddCommGroup F] {f : Ω → F} (ha : 0 ≤ A)
    (hm : AEStronglyMeasurable f μ) (hc : eLpNorm f n μ ≤ ENNReal.ofReal A) :
    Major P E n (fun z => ‖f z‖) A :=
  ⟨ha,fun z => ‖f z‖,hm.norm,by rw [eLpNorm_norm];exact hc,
    fun _ => norm_nonneg _,.of_forall fun _ => le_rfl⟩

theorem fixed (hn : 0 < n) (ha : 0 ≤ A) : Major P E n (fun _ => A) A := by
  refine ⟨ha,fun _ => A,aestronglyMeasurable_const,?_,fun _ => ha,.of_forall fun _ => le_rfl⟩
  rw [eLpNorm_const' _ (by positivity) (by simp),measure_univ,ENNReal.one_rpow,mul_one,
    ← ofReal_norm_eq_enorm,Real.norm_of_nonneg ha]

theorem add (h : Major P E n u A) (k : Major P E n v B) (hn : 0 < n := by decide) :
    Major P E n (fun z => u z + v z) (A+B) := by
  obtain ⟨ha,U,hm,hc,hu,he⟩ := h
  obtain ⟨hb,V,hv,hd,hv',hf⟩ := k
  refine ⟨add_nonneg ha hb,U+V,hm.add hv,?_,fun z => add_nonneg (hu z) (hv' z),
    (he.and hf).mono fun _ hz => add_le_add hz.1 hz.2⟩
  rw [ENNReal.ofReal_add ha hb]
  exact (eLpNorm_add_le hm hv (by exact_mod_cast (show 1 ≤ n from hn))).trans (add_le_add hc hd)

theorem scale (h : Major P E n u A) (hb : 0 ≤ B) :
    Major P E n (fun z => B*u z) (B*A) := by
  obtain ⟨ha,U,hm,hc,hu,he⟩ := h
  refine ⟨mul_nonneg hb ha,B • U,hm.const_smul B,?_,
    fun z => mul_nonneg hb (hu z),he.mono fun _ hz => mul_le_mul_of_nonneg_left hz hb⟩
  rw [eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg hb,ENNReal.ofReal_mul hb]
  exact mul_le_mul_of_nonneg_left hc (zero_le _)

theorem product (h : Major P E (2*n) u A) (k : Major P E (2*n) v B)
    (hv : ∀ z, 0 ≤ v z) :
    Major P E n (fun z => u z * v z) (A*B) := by
  obtain ⟨ha,U,hm,hc,hu',he⟩ := h
  obtain ⟨hb,V,hl,hd,hv',hf⟩ := k
  refine ⟨mul_nonneg ha hb,U*V,hm.mul hl,?_,fun z => mul_nonneg (hu' z) (hv' z),
    (he.and hf).mono fun z hz => mul_le_mul hz.1 hz.2 (hv z) (hu' z)⟩
  haveI ht : ENNReal.HolderTriple ((2*n:ℕ):ℝ≥0∞) ((2*n:ℕ):ℝ≥0∞) (n:ℝ≥0∞) := by
    constructor
    rw [Nat.cast_mul,Nat.cast_ofNat,ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)),
      ← add_mul,← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  rw [ENNReal.ofReal_mul ha]
  exact (eLpNorm_smul_le_mul_eLpNorm (hpqr := ht) hl hm).trans
    (mul_le_mul hc hd (zero_le _) (zero_le _))

end Major
end Critical.Trajectory.FirstContact.Outer.Start
