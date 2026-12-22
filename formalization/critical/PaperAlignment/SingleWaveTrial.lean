import PaperAlignment.SingleWaveDelta

/-! Spectral averaging controls jumps of the absolute displacement, by the reverse triangle inequality. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance singleWaveTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 780000

variable (f₀ : RealVector)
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

variable {c₀ : ℝ} (e : Schedule c₀) (m₀ u v : ℕ) {rr : Rates e.budget} {p : Activation rr}
  (o : ActiveRadius e.β (scale m₀))
  (z : Parametrization (m.pairLaw W φ i r j t n p₀))
local instance singleWaveTrialSpace : MeasurableSpace z.X := z.space

def WaveSite (d : Kinetic) (a : RealAxis.HeatSymbol) (p : Activation rr) :=
  Nonempty (ExtraLift.Site (m.world W φ i r j n hp)
    (Cells.mean (Cells.difference (m.actualWave f₀ W φ i r B c d a hn j e m₀ u v) t) p₀)
    (m.waveCharge f₀ i r B c d a hn j e m₀ u v t o ((r.tiles j).region (q.R*N) t) ∘ project t)
    (siteFactor p m₀ o (field e m₀ u) (Node.overlap q.R (scale m₀))⁻¹)
    (Real.exp (-p.K*scale m₀-5*o.n)))

theorem single_wave_trial (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ N i n L B)
    (hq : 32*enlarge (m.separation φ L B) < q.R) (hk : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k)
    (hd : ∀ x, (matrixKinetic G hG).D (unitTorusDomainConjugation x) =
      unitTorusL2Conjugation ((matrixKinetic G hG).D x))
    (ht : Small e m₀) (hv : v ∈ Finset.range e.n) (hu : r.t (j+1) ≤ (e.d m₀)^2)
    (ho : o.w^2 = r.t (j+1))
    (hf : multiplier uniformCost q.δ*n^58 ≤ (Node.overlap q.R (scale m₀))⁻¹*(scale m₀)^p.p)
    (hc : Large (4*q.R) uniformCost q.δ n)
    (hN : 1 ≤ N) (hs : N = scale m₀) (hK : p.K ≤ 6) (hon : o.n ≤ 2*N)
    (π : z.X × ℝ → World j (r.tiles j).n) (hπ : Measurable π)
    (hz : z.ν.map π = (m.world W φ i r j n hp).val) (he : project t ∘ π = z.read)
    (h₀ : z.h = slide n) (h₁ : 100*N ≤ z.L)
    (hr : z.ν.real (m.rejected W φ i r B j z) ≤ Real.exp (-179*N))
    (hx : ∀ x : z.X × ℝ, Clear i (B/2) ((z.read x).2.1 0) →
      (∀ k ≤ j, ‖jitter r j n k (z.read x).2.1‖ ≤ 1/32) →
      m.Straight i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j φ
        ((r.tiles j).center t) (m.lineRadius φ i r n j) (Real.sqrt (r.t (j+1)/2))
        x.2 (slide n) (fun y => z.read (x.1,y))) :
    m.WaveSite f₀ W φ i r c hn j t hp e m₀ u v o (matrixKinetic G hG) (matrixHeat G hG) p := by
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  unfold WaveSite
  rw [show Real.exp (-p.K*scale m₀-5*o.n) = Real.exp (-p.K*N-5*o.n) by rw [hs]]
  refine z.extend π hπ hz (project t) he (m.waveDelta f₀ i r B c d a hn j e m₀ u v t)
    _ _ _ N p.K o.n (m.measured_waveRelative_delta f₀ i r B c d a hn j e m₀ u v t)
    (fun x => (m.waveRelative_le f₀ i r B c d a hn j e m₀ u v t x).trans
      (waveCrude f₀ (m.staged i r B c d a hn j j) x.1 t x.2.1 e m₀ u v ht))
    (m.waveRelative_difference_mean f₀ W φ i r B c d a hn j e m₀ u v t hp ht)
    (measurable_project t) hN hon hK (h₀.trans_le hg.rate.unit) h₁ _
    (m.rejected_measurable W φ i r B j z) hr ?_
  have h := m.read_exterior W φ i r B c d a hn j t z hp hg.rate.large hj
    (m.separation_bound φ i r hl hb hg.rate.large j hj)
  filter_upwards [h] with x hex hgood
  obtain ⟨hl',hv'⟩ := margins i r B j (n := n) (u := (z.read x).2.1) hgood
  rw [h₀]
  obtain ⟨y⟩ := m.wave_transfer f₀ φ i r c hn j t hG e m₀ u v o hl hb hg hq hk hm hj hd ht hv hu ho hf hc
    (fun y => z.read (x.1,y)) x.2 (hx x hl' hv') hex
  exact y.dominate (fun _ => m.waveRelative_le f₀ i r B c d a hn j e m₀ u v t _)

end Critical.Shield.Method
