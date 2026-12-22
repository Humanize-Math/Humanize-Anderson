import Critical.TransitPadDirection

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance transitPadTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Channel Local
open Metric

namespace Pad

local instance TransitPadTapeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance TransitPadTapeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {m : ℕ} (h : m ≤ n)

theorem distinguish {Z E : Type} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {f g : Z → E}
    (h : ∀ L : E →L[ℝ] ℝ, ∀ᵐ z ∂μ, L (f z) = L (g z)) : f =ᵐ[μ] g := by
  choose L h₁ h₂ using fun n => exists_dual_vector'' ℝ (denseSeq E n)
  filter_upwards [ae_all_iff.mpr (fun n => h (L n))] with z hz
  by_contra hn
  let w := f z - g z
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt w (half_pos hw)
  have hx : L i w = 0 := by rw [show w = f z - g z from rfl,map_sub,sub_eq_zero,hz]
  have hh := (L i).le_opNorm (w - denseSeq E i)
  rw [map_sub,hx,zero_sub,norm_neg,h₂,Real.norm_eq_abs] at hh
  change |‖denseSeq E i‖| ≤ _ at hh
  rw [abs_of_nonneg (norm_nonneg _)] at hh
  have hu := hh.trans (mul_le_of_le_one_left (norm_nonneg _) (h₁ i))
  rw [dist_eq_norm] at hi
  linarith only [norm_sub_norm_le w (denseSeq E i),hu,hi]

abbrev short (a : Fin n → Channel) := fun i : Fin m => a (index h i)

def tape (a : Fin n → Channel) : Raw.Tape a →L[ℝ] Raw.Tape (short h a) where
  toFun := fun x => (fun i => x.1 (index h i),fun i => x.2 (index h i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by exact (continuous_pi fun i =>
    (continuous_apply _).comp continuous_fst).prodMk (continuous_pi fun i =>
      (continuous_apply _).comp continuous_snd)

theorem tape_full (a : Fin n → Channel) (z : ℕ → Ω) :
    tape h a (Raw.full W a z) = Raw.full W (short h a) z := rfl

theorem tape_shift (a : Fin n → Channel) (x : Directions n) :
    tape h a (Raw.fullShift a x) = Raw.fullShift (short h a) (down h x) := by
  apply Prod.ext
  · funext i
    change (a (index h i)).lift (coord n (index h i) x) =
      (a (index h i)).lift (coord m i (down h x))
    rw [coord_apply,coord_apply,down_apply]
  funext i
  change Raw.lift (coord n (index h i) x) = Raw.lift (coord m i (down h x))
  rw [coord_apply,coord_apply,down_apply]

theorem tape_probe (a : Fin n → Channel) (L : Raw.Tape (short h a) →L[ℝ] ℝ) :
    probe (Raw.fullShift a) (L.comp (tape h a)) =
      (down h).adjoint (probe (Raw.fullShift (short h a)) L) := by
  apply ext_inner_left ℝ
  intro u
  rw [probe_eval,ContinuousLinearMap.comp_apply,tape_shift,
    ContinuousLinearMap.adjoint_inner_right,probe_eval]

variable {x : UnitTorus} {R : ℝ} (hR : 0 < R)

theorem symmetry {k : RealTorusL2 →ₗᵢ[ℝ] Directions n} (u v : Directions n) :
    ⟪u,project k v⟫_ℝ = ⟪project k u,v⟫_ℝ := by
  change ⟪u,k.toContinuousLinearMap (k.toContinuousLinearMap.adjoint v)⟫_ℝ =
    ⟪k.toContinuousLinearMap (k.toContinuousLinearMap.adjoint u),v⟫_ℝ
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_right k.toContinuousLinearMap]

theorem up_project (l : ℕ) (u : Directions (m+1)) :
    project (region n l x hR) ((down (Nat.succ_le_succ h)).adjoint u) =
      (down (Nat.succ_le_succ h)).adjoint (project (region m l x hR) u) := by
  apply ext_inner_left ℝ
  intro v
  rw [symmetry,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right,symmetry]
  unfold region
  rw [Window.restrict_eq,Window.restrict_eq]
  rfl

theorem local_field (l : ℕ) (a : Fin (n+1) → Channel) :
    ∀ᵐ z ∂ν₀, tape (Nat.succ_le_succ h) a (Raw.localField W a (region n l x hR) z) =
      Raw.localField W (short (Nat.succ_le_succ h) a) (region m l x hR) z := by
  refine distinguish (f := fun z => tape (Nat.succ_le_succ h) a
    (Raw.localField W a (region n l x hR) z))
    (g := Raw.localField W (short (Nat.succ_le_succ h) a) (region m l x hR)) ?_
  intro L
  let e := Nat.succ_le_succ h
  have h₁ := Raw.projected_field W (a:=a) (region n l x hR) (L.comp (tape e a))
  have h₂ := Raw.projected_field W (a:=short e a) (region m l x hR) L
  rw [tape_probe e,up_project h] at h₁
  filter_upwards [h₁,h₂,sample W e (project (region m l x hR) (probe (Raw.fullShift (short e a)) L))] with z h₃ h₄ h₅
  exact h₃.symm.trans (h₅.trans h₄)

end Pad
end Critical.Tangent.Cylindrical
