import PaperAlignment.CommonPhiSampled
import PaperAlignment.CommonPhiStart
import PaperAlignment.CommonPhiScalar
import Critical.OriginMatch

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

open Tangent.Origin TwoLoop.Return
namespace PhiTable
variable {d : PhiTable μ N N θ} {φ : UnitTorusMollifier} {Gₐ : KineticMatrix}
  {L c : ℝ}

/-- The scalar lattice coefficient, two microscopic errors with the
mass constraint, geometry of the initial columns and the individual
transitions. No abstract direction or readings appear as input. -/
def Expansions (d : PhiTable μ N N θ) (φ : UnitTorusMollifier) (Gₐ : KineticMatrix)
    (C L c g : ℝ) : Prop :=
  let T := d.physicalReadings
  let ℓ := stretch N N θ L
  let ε := Real.exp (-L)
  let τ := Tangent.Radii.radius N N θ 0 ^ 2
  |jetSum φ ε ((ε*ℓ)^2) Gₐ - coefficient Gₐ| ≤ C/2*N^(-1/50:ℝ) ∧
  Remainders (contractions φ Gₐ ε ℓ c) (T.m 0) (T.b 0) C (root N) g ℓ ∧
  ∀ a b, Matched (T.m 0) (T.b 0) C (coefficient Gₐ) N g a b →
    |a| ≤ 2*C*Tangent.Radii.amplitude N N θ L g ^ 2 →
    d.Startup C g a b (Difference.mode φ ε τ Gₐ g b) ∧
    ∀ (r : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64),
      let z := r.geometry d.fit hg hq
      d.Passes (z.budget r.ready) z.size a b

theorem Expansions.calibrated (h : d.Expansions φ Gₐ C L c g)
    (hw : BroadWindow φ J C N) (hc : 1 ≤ C) (hl : N ≤ L) (hu : L ≤ N+1)
    (hg : 0 < g) (hq : g^2*N ≤ 64) (hm : |c-1| ≤ 2*J*g^2/(Real.exp (-L))^2)
    (hG : matrixCube Gₐ (1/8)) :
    PhiRows d.physicalReadings C (coefficient Gₐ) N θ L g := by
  obtain ⟨hjet,hR,hS⟩ := h
  obtain ⟨hs,hb⟩ := hw d.fit hl hu hg hq hm hG hjet
  refine ⟨hR.leading hb hs (zero_lt_one.trans d.fit.positive) rfl,?_⟩
  intro a b hm ha r _ hg hq
  obtain ⟨ht,hp⟩ := hS a b hm ha
  exact ht.launch hc r hg hq (hp r hg hq)

end PhiTable
end Critical.Shield.Prescribed
