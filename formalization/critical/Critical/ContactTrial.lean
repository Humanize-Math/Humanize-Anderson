import Critical.ContactEquality
import Critical.ContactPlace
import Critical.NodeExtension

/-! Payment of a first-contact cell. The auxiliary exponent only
encodes the additive error and is uniform over the actual mesh. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B i))
  (c : ℝ) (hn : 0 < n)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {G : KineticMatrix} (hG : matrixCube G (1/8))

open Collar



open Collar.Node

open Trajectory.FirstContact
variable (T : UnitTorusOperator) (f : UnitTorusL2) {δ : ℝ} (o : ActiveRadius δ N)
  (z : Parametrization (m.pairLaw W φ i r j t n p₀))
local instance contactSpace : MeasurableSpace z.X := z.space

def ContactSite (d : Kinetic) (a : RealAxis.HeatSymbol) :=
  Nonempty (ExtraLift.Site (m.world W φ i r j n hp)
    (Cells.mean (Cells.difference (maskedScore (normalProduct (Seed.product P))
      (m.live W φ i r B c d a hn j) T (coupling i.strength i.ε) f) t) p₀)
    (m.chargeScore i r B c d a hn j T f t o ((r.tiles j).region (q.R*N) t) ∘ project t)
    (scoreCost f uniformCost q.δ n (coupling i.strength i.ε)*(o.w^2)⁻¹)
    (Real.exp (-7*o.n)))

theorem contact_trial (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ N i n L B)
    (hq : 32*enlarge (m.separation φ L B) < q.R) (hk : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k)
    (hd : ∀ x, (matrixKinetic G hG).D (unitTorusDomainConjugation x) =
      unitTorusL2Conjugation ((matrixKinetic G hG).D x))
    (hT : HeatProfile T) (hf : unitTorusL2Conjugation f = f)
    (hfloor : (micro L B i/2)⁻¹*((coupling i.strength i.ε)^5)⁻¹ ≤ Real.exp (5*n))
    (ho : o.w^2 = r.t (j+1))
    (hs' : SmallBounds (4*q.R) uniformCost q.δ n)
    (hc : Large (4*q.R) uniformCost q.δ n) (hN : 1 ≤ N) (hon : o.n ≤ 2*N)
    (π : z.X × ℝ → World j (r.tiles j).n) (hπ : Measurable π)
    (hz : z.ν.map π = (m.world W φ i r j n hp).val) (he : project t ∘ π = z.read)
    (h₀ : z.h = slide n) (h₁ : 100*N ≤ z.L)
    (hr : z.ν.real (m.rejected W φ i r B j z) ≤ Real.exp (-179*N))
    (hx : ∀ x : z.X × ℝ, Clear i (B/2) ((z.read x).2.1 0) →
      (∀ k ≤ j, ‖jitter r j n k (z.read x).2.1‖ ≤ 1/32) →
      m.Straight i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j φ
        ((r.tiles j).center t) (m.lineRadius φ i r n j) (Real.sqrt (r.t (j+1)/2))
        x.2 (slide n) (fun y => z.read (x.1,y))) :
    m.ContactSite W φ i r c hn j t hp T f o (matrixKinetic G hG) (matrixHeat G hG) := by
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  have hn' := zero_lt_one.trans_le hN
  have he' : Real.exp (-7*o.n) = Real.exp (-(2*o.n/N)*N-5*o.n) := by
    congr 1
    rw [neg_mul (2*o.n/N),div_mul_cancel₀ _ hn'.ne']
    ring
  unfold ContactSite
  rw [he']
  refine z.extend π hπ hz (project t) he (m.scoreDifference i r B c d a hn j T f t)
    _ _ _ N (2*o.n/N) o.n (m.measured_score i r B c d a hn j T f t hT hg.rate.first)
    (fun x => hT.crude hg.rate.first f
      ((m.staged i r B c d a hn j j).sample (Function.update x.1 t true))
      ((m.staged i r B c d a hn j j).sample (Function.update x.1 t false)) x.2.1)
    (m.score_mean W φ i r B c d a hn j T f t hp hT hg.rate.first)
    (measurable_project t) hN hon ((div_le_iff₀ hn').mpr (by linarith only [hon,hn'])) (h₀.trans_le hg.rate.unit) h₁ _
    (m.rejected_measurable W φ i r B j z) hr ?_
  have h := m.read_exterior W φ i r B c d a hn j t z hp hg.rate.large hj
    (m.separation_bound φ i r hl hb hg.rate.large j hj)
  filter_upwards [h] with x hex hgood
  obtain ⟨hl',hv'⟩ := margins i r B j (n := n) (u := (z.read x).2.1) hgood
  rw [h₀]
  exact m.score_transfer φ i r c hn j t hG T f o hl hb hg hq hk hm hj hd hT hf hfloor ho hs' hc
    (fun y => z.read (x.1,y)) x.2 (hx x hl' hv') hex

end Critical.Shield.Method
