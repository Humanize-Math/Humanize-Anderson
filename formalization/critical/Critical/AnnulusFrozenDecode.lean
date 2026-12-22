import Critical.AnnulusFrozenCenter
import Critical.AnnulusGrid

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenDecodeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Cylindrical.Local TopologicalSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {n : ℕ} {S : (ℕ → Ω) → E} {J : Channel.Directions n →L[ℝ] E}

omit [BorelSpace E] [MeasurableSpace E] [CompleteSpace E] in
theorem agree_dual {X Y : α → E} (h : ∀ L : E →L[ℝ] ℝ, ∀ᵐ z ∂μ, L (X z) = L (Y z)) :
    X =ᵐ[μ] Y := by
  choose L h₁ h₂ using fun n => exists_dual_vector'' ℝ (denseSeq E n)
  filter_upwards [ae_all_iff.mpr (fun i => h (L i))] with z hz
  by_contra hn
  let w := X z-Y z
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt w (half_pos hw)
  have he : L i w = 0 := by
    rw [show w = X z-Y z from rfl,map_sub,hz,sub_self]
  have hh := (L i).le_opNorm (w - denseSeq E i)
  rw [map_sub,he,zero_sub,norm_neg,h₂,Real.norm_eq_abs] at hh
  change |‖denseSeq E i‖| ≤ _ at hh
  rw [abs_of_nonneg (norm_nonneg _)] at hh
  have hu := hh.trans (mul_le_of_le_one_left (norm_nonneg _) (h₁ i))
  rw [dist_eq_norm] at hi
  linarith only [norm_sub_norm_le w (denseSeq E i),hu,hi]

def scalar (v : Channel.Directions n) (x : Tape) := ∑ j : Fin n, x j (v j)

theorem scalar_meas (v : Channel.Directions n) : Measurable (scalar v) :=
  Finset.measurable_sum _ fun _ _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

omit [SecondCountableTopology E] [CompleteSpace E] in
theorem Realizer.scalar_eq (u : Realizer W S) (h : (Channel.joint W n).Test S J)
    (L : E →L[ℝ] ℝ) :
    ∀ᵐ x ∂tapeLaw W, scalar (probe J L) x = L (u.read x) := by
  change ∀ᵐ x ∂tapeLaw W, scalar (probe J L) x = (L ∘ u.read) x
  rw [tapeLaw,ae_map_iff (project_meas W).aemeasurable
    (measurableSet_eq_fun (scalar_meas (probe J L)) (L.continuous.measurable.comp u.meas))]
  filter_upwards [u.version,h.linear L] with z hz hL
  rw [Function.comp_apply,hz]
  exact hL

namespace Reveal

variable (U : Reveal)

def slice (v : Channel.Directions n) : Channel.Directions n :=
  (WithLp.equiv 2 _).symm fun i => U.part i (v i)

theorem scalar_splice (v : Channel.Directions n) :
    ∀ᵐ z ∂(ν₀).prod (ν₀), scalar v (U.splice (project W z.1,project W z.2)) =
      scalar (U.slice v) (project W z.1) +
        (scalar v (project W z.2) - scalar (U.slice v) (project W z.2)) := by
  let d := Channel.joint W n
  have h₀ : ∀ᵐ z ∂ν₀, scalar (0 : Channel.Directions n) (project W z) = 0 := by
    have hu := d.scalar 0 0
    rw [zero_smul] at hu
    simp only [zero_mul] at hu
    exact hu
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h₀,Measure.quasiMeasurePreserving_snd.ae
      (d.subtract v (U.slice v))] with z hz hs
  have he : scalar (v-U.slice v) (project W z.2) =
      scalar v (project W z.2) - scalar (U.slice v) (project W z.2) := hs
  rw [← he]
  have hh : scalar v (U.splice (project W z.1,project W z.2)) =
      scalar (U.slice v) (project W z.1) + (scalar (v-U.slice v) (project W z.2) -
      scalar (0 : Channel.Directions n) (project W z.2)) := by
    simp only [scalar,splice,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rfl
  rw [hh,hz,sub_zero]

def ofWindow (w : Cylindrical.Local.Window n) : Reveal where
  region i := if h : i < n then w.S ⟨i,h⟩ else ∅
  measured i := by split; exact w.measured _; exact MeasurableSet.empty

theorem slice_eq (w : Cylindrical.Local.Window n) (v : Channel.Directions n) :
    (ofWindow w).slice v = w.restrict v := by
  ext i : 1
  change projection _ ((ofWindow w).measured i) (v i) = cut (w.S i) (w.measured i) (v i)
  have he : (ofWindow w).region i = w.S i := by simp only [ofWindow,dif_pos i.isLt]
  apply Lp.ext
  filter_upwards [cut_ae _ ((ofWindow w).measured i) (v i),cut_ae _ (w.measured i) (v i)]
    with x hx hy
  exact hx.trans ((congrArg (fun s : Set UnitTorus => s.indicator (v i) x) he).trans hy.symm)

end Reveal
end Pieces
end Critical.Tangent.Even
