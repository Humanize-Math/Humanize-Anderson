import PaperAlignment.CommonPhiIteration
import Critical.OriginDirections

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open TwoLoop.Return.Difference
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {N A C θ g H J a b : ℝ} {j : ℕ}
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ

namespace PhiTable
variable (d : PhiTable μ N A θ) {X : Bloc}
local notation "load₀" => d.physicalReadings

open Tangent.Origin
variable {d}

/-- Initial estimates are only needed on the length, mass, variance and
kinetic columns. The length column is centered at Y. -/
def Startup (d : PhiTable μ N A θ) (C g a b : ℝ) (Y : Grid 4 → ℝ) : Prop :=
  let T := d.physicalReadings
  let M := g*N^(-1/50:ℝ)
  let α := N^(1/2000:ℝ)
  Partials (T.m 0) (T.b 0) C g (1/20) ∧
  Columns (T.D 0) a b g (C*M) C ∧
  Directions (T.F 0) (d.meanField 0) Y a b g (α*g*M) (1/20) ∧
  ShortTests Y (α*g*M/2) ∧
  (d.table 0).Initial μ (rad 0^2) a b g (α*g^3*M) (α*g^3) ∧
  ∀ X, d.validMean X 0

theorem third_zero {K : ℝ} (hg : 0 < g)
    (ht : (d.table 0).Initial μ (rad 0^2) a b g H K) :
    ∀ X, d.validThird X 0 := by
  obtain ⟨L,hL⟩ := (d.good 0).linear
  rintro ⟨l,m,t,u⟩
  have he : (l,m,t,u) = l • (1,a,b,0) + (m-l*a) • (0,1,0,0) +
      ((t-l*b)/g) • (0,0,g,0) + ((0,0,0,u) : Bloc) := by
    simp [Prod.smul_mk,hg.ne']
  let f := (d.table 0).readings μ
  change Cubic.Price (rad 0^2) (Cubic.charge (rad 0^2) (f (l,m,t,u))) (f (l,m,t,u))
  unfold f
  rw [← hL,he,map_add,map_add,map_add,map_smul,map_smul,map_smul,hL,hL,hL,hL]
  exact ((((ht.length.scale l).add (ht.mass.scale (m-l*a))).add
    (ht.noise.scale ((t-l*b)/g))).add (ht.kinetic u)).sharp

theorem Startup.launch {Y : Grid 4 → ℝ} (h : d.Startup C g a b Y)
    (hc : 1 ≤ C) (r : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64) :
    let T := d.physicalReadings
    let z := r.geometry d.fit hg hq
    let p := z.budget r.ready
    d.Passes p z.size a b →
      T.Initial p z.size a b ∧ T.Iteration p z.size a b := by
  obtain ⟨hs,hd,hf,hy,hu,hm⟩ := h
  have hn := zero_lt_one.trans d.fit.positive
  have hM : 0 ≤ g*N^(-1/50:ℝ) := by positivity
  intro T z p hstep
  refine ⟨initial_of_columns hM hs hd ?_ (hu.columns hg (d.good 0)),
    Passes.iteration r hg hq hc hm (third_zero hg hu) hstep⟩
  exact Directions.mean hf (d.reading_matrix 0 (Nat.zero_le _)) hy

end PhiTable
end Critical.Shield.Prescribed
