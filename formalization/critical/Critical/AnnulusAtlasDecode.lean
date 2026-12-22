import Critical.AnnulusAtlasRecover
import Critical.AnnulusAtlasField

/-! The raw Gaussian records determine the full white noise restricted to the selected region. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasDecodeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 115000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance annularAtlasDecodeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularAtlasDecodeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


theorem recover_sample (u : RealTorusL2) :
    ∀ᵐ z ∂(P : Measure Ω), recover u (sample W z) = W.evaluate u z :=
  compressed_sum W (Gauss.ofWhite W) (ContinuousLinearMap.id ℝ _)
    (fun _ => le_rfl) (measured W) u

variable (a : Fin n → Channel)

def read (u : Directions n) (x : Tape a) := ∑ i, recover (u i) (x.2 i)

theorem read_measurable (u : Directions n) : Measurable (read a u) := by
  refine Finset.measurable_sum (Finset.univ : Finset (Fin n))
    (f:=fun i (x : Tape a) => recover (u i) (x.2 i)) fun i _ => ?_
  have he : Measurable (fun x : Tape a => (u i,x.2 i)) :=
    measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)
  simpa only [Function.comp_def,Function.uncurry_def] using recover_measurable.comp he

theorem read_full (u : Directions n) :
    ∀ᵐ z ∂ν₀, read a u (full W a z) = (joint W n).read u z := by
  have he (i : Fin n) : ∀ᵐ z ∂ν₀,
      recover (u i) (sample W (z i)) = W.evaluate (u i) (z i) := by
    have hh := (Seed.projection P i).quasiMeasurePreserving.ae (recover_sample W (u i))
    exact hh
  filter_upwards [ae_all_iff.mpr he] with z hz
  simp only [read,full,source,hz]
  rfl

variable (k : RealTorusL2 →ₗᵢ[ℝ] Directions n)

def projectSlot (i : Fin n) : RealTorusL2 →L[ℝ] Directions n :=
  k.toContinuousLinearMap.comp (k.toContinuousLinearMap.adjoint.comp
    (coord n i).adjoint)

theorem projectSlot_contract (i : Fin n) (u : RealTorusL2) : ‖projectSlot k i u‖ ≤ ‖u‖ := by
  let L := k.toContinuousLinearMap
  have hl : ‖L.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint,LinearIsometryEquiv.norm_map]
    refine L.opNorm_le_bound zero_le_one fun x => ?_
    change ‖k x‖ ≤ 1*‖x‖
    rw [k.norm_map,one_mul]
  change ‖k (L.adjoint ((coord n i).adjoint u))‖ ≤ _
  rw [k.norm_map]
  refine (L.adjoint.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans ?_)
  refine ((coord n i).adjoint.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [ContinuousLinearMap.adjoint,LinearIsometryEquiv.norm_map]
  exact coord_le _ _

def axisEntry (i : Fin n) (r : ℕ) : Tape a →L[ℝ] ℝ :=
  (entry r).comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

theorem axis_probe (i : Fin n) (r : ℕ) :
    probe (fullShift a) (axisEntry a i r) = (coord n i).adjoint (axis r) := by
  apply ext_inner_left ℝ
  intro u
  rw [probe_eval,ContinuousLinearMap.adjoint_inner_right]
  exact entry_lift (coord n i u) r

theorem read_local_slot (i : Fin n) (u : RealTorusL2) :
    ∀ᵐ z ∂ν₀, recover u ((Raw.localField W a k z).2 i) =
      (joint W n).read (projectSlot k i u) z := by
  refine compressed_sum W (joint W n) (projectSlot k i) (projectSlot_contract k i)
    (X:=fun z => (Raw.localField W a k z).2 i) (fun r => ?_) u
  have hh := (Raw.local_test W a k).linear (axisEntry a i r)
  rw [Projection.local_probe,projection_probe,axis_probe] at hh
  exact hh.mono fun _ hz => hz.symm

end Raw
end Critical.Tangent.Cylindrical

