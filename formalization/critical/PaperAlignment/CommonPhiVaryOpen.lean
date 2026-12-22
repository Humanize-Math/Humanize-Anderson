import PaperAlignment.CommonPhiVaryReading

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryOpenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Lifts (MatrixData)
namespace MovingCap
local notation "Args" => (ℝ × State) × MatrixData
variable {X : ℝ} (p : a.Account X) {j : ℕ} (hj : j ≤ a.grid.k)
local notation "𝓘" => Subtype (a.grid.arc j)
local notation "𝓧" => Charts a

variable (hs : -s ∈ a.grid.arc j)

/-- Simultaneous limit at moving base points. The perturbation in each
individual difference leaves the reference matrix unchanged. -/
def SmallSlope (d : Args) (v : State) (σ : ℝ) (f : UnitTorusL2) (C : ℝ) : Prop :=
  ∀ᶠ z : Args × ℝ in 𝓝 (d,0),
    dist (monitor hj hs σ f (z.1+z.2 • slope v)) (monitor hj hs σ f z.1) ≤ |z.2| * C

theorem small_of_sequences {d : 𝓧} (v : State) (σ : ℝ) (f : UnitTorusL2) (C : ℝ)
    (test : ∀ {θ l : ℕ → ℝ} {y : ℕ → State} {H : ℕ → KineticMatrix}
      {hH : ∀ i, matrixCube (H i) (1/8)}
      (u : ∀ i, PhiPlane a (hH i) (ray (l i) (y i) v (θ i)))
      (w : ∀ i, PhiPlane a (hH i) (input (l i) (y i))),
    Tendsto l atTop (𝓝 d.val.1.1) → Tendsto y atTop (𝓝 (bare d.val)) → Tendsto θ atTop (𝓝[≠] (0:ℝ)) →
    PhiPlane.Approaching H (reference d) →
    ∀ᶠ i in atTop, dist (((u i).exposure hj hs).average (Seed.product P) σ f)
      (((w i).exposure hj hs).average (Seed.product P) σ f) / |θ i| ≤ C) :
    SmallSlope hj hs d.val v σ f C := by
  let shift (z : Args × ℝ) := z.1 + z.2 • slope v
  have hh : Continuous shift := continuous_fst.add (continuous_snd.smul continuous_const)
  have he : shift (d.val,0) = d.val := by simp only [shift,zero_smul,add_zero]
  have hb : ∀ᶠ z : Args × ℝ in 𝓝 (d.val,0), z.1 ∈ admissible a ∧ shift z ∈ admissible a :=
    ((continuous_fst.tendsto (d.val,(0:ℝ))).eventually ((admissible_open a).mem_nhds d.property)).and
      ((hh.tendsto (d.val,(0:ℝ))).eventually ((admissible_open a).mem_nhds (by rw [he]; exact d.property)))
  unfold SmallSlope
  by_contra hn
  have bad := (show ∃ᶠ z : Args × ℝ in 𝓝 (d.val,0),
      ¬dist (monitor hj hs σ f (shift z)) (monitor hj hs σ f z.1) ≤ |z.2| * C from
        by simpa only [Filter.Frequently,not_not] using hn)
  obtain ⟨z,hz,hbad⟩ := exists_seq_forall_of_frequently (bad.and_eventually hb)
  let b (i : ℕ) : 𝓧 := ⟨(z i).1,(hbad i).2.1⟩
  let θ (i : ℕ) := (z i).2
  have ht : Tendsto b atTop (𝓝 d) := tendsto_subtype_rng.mpr hz.fst_nhds
  have hθ (i) : θ i ≠ 0 := by
    intro hi
    apply (hbad i).1
    change (z i).2 = 0 at hi
    simp only [shift,hi,zero_smul,add_zero,dist_self,abs_zero,zero_mul,le_refl]
  let l (i : ℕ) := (z i).1.1.1
  let y (i : ℕ) := bare (z i).1
  have hu (i) : PhiPlane a (reference_cube (b i)) (ray (l i) (y i) v (θ i)) := by
    have hc : Position a (PhysicalCap.fromVariance (shift (z i)).1) :=
      Filter.Eventually.self_of_nhds (hbad i).2.2.2
    rw [show PhysicalCap.fromVariance (shift (z i)).1 = ray (l i) (y i) v (θ i)
      from motion_eq (hbad i).2.1 v _] at hc
    exact ⟨hc⟩
  have hw (i) : PhiPlane a (reference_cube (b i)) (input (l i) (y i)) := plane (b i)
  have hf := test hu hw hz.fst_nhds.fst_nhds.fst_nhds
    ((bare_cont.tendsto _).comp hz.fst_nhds)
    (tendsto_nhdsWithin_iff.mpr ⟨hz.snd_nhds,.of_forall hθ⟩) (approaching ht)
  obtain ⟨i,hi⟩ := hf.exists
  apply (hbad i).1
  rw [monitor_eq hj hs (hbad i).2.2 (hu i) (motion_eq (hbad i).2.1 v _)
    (reference_eq (z i).1 v _),monitor_eq hj hs (hbad i).2.1 (hw i) rfl rfl,mul_comm _ C]
  exact (div_le_iff₀ (abs_pos.mpr (hθ i))).mp hi

end MovingCap
end Critical.Shield.Prescribed
