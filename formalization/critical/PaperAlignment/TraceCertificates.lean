import Critical.SamplingLayers
import PaperAlignment.TracePrecision
import PaperAlignment.TraceFailures

/-! Simultaneous high precision certificates. The exponent is chosen
before the threshold, uniformly in the number of cells. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
def DeepSites (D : ℝ) (E : Fin (r.tiles j).n → Set UnitTorus) (A δ : ℝ) : Prop :=
  ∀ p₀ ∈ Set.Icc (0:ℝ) 1, ∀ t : Fin (r.tiles j).n,
    ∃ p : Parametrization (m.pairLaw W φ i r j t n p₀),
      D*N ≤ p.L ∧ p.bad = ∅ ∧ m.Safe W φ i r B c d a hn j t (E t) A δ p

end Method
end Critical.Shield

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B i))
  (c : ℝ) (hn : 0 < n)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {G : KineticMatrix} (hG : matrixCube G (1/8))

open Collar


theorem deep_cells {D : ℝ} (hd : 100 ≤ D) (hN : 0 ≤ N) (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ N i n L B)
    (basis : m.ReadyBasis φ L B) (hk : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k)
    (e : Constants m (enlarge (m.separation φ L B))) (ht : e.tunedFor D n) :
    let d := matrixKinetic G hG
    let a := matrixHeat G hG
    let l := m.staged i r B c d a hn j j
    (∀ t x, RankBound l x t n) →
    m.DeepSites W φ i r B c d a hn j D ((r.tiles j).region (q.R*N))
      (q.A N (r.t (j+1))) q.δ := by
  intro d a l hr p₀ hp t
  let z := (r.tiles j).center t
  let w := Real.sqrt (r.t (j+1)/2)
  let R := m.lineRadius φ i r n j
  let b := e.actual m φ i r j hl hb hg hj basis.normalized z c d a 0
  have hc : micro L B i*(|c-1| + B/i.ε^2) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (micro_pos hl hb i).le).trans
      (micro_bound hl hb i)
  have hd' : (e.pars hg.rate.large (r.pos (j+1))).δ/2 ≤ 10*q.setup.δ := by
    change 20*q.setup.δ/2 ≤ _
    exact le_of_eq (by ring)
  obtain ⟨hv,hV⟩ := e.precision m φ i r j hg.rate.large z
  obtain ⟨hs,hA⟩ := ht hg.rate.large (r.pos (j+1))
  have hR : 0 < R := Constants.line_pos m φ i r j hn
  have hw : 0 < w := Real.sqrt_pos.mpr (half_pos (r.pos _))
  obtain ⟨p,h₀,h₁,h₂,h₃⟩ := b.certificate_at (D := D) W φ t hp z hG rfl rfl hk hg.fits hg.good hj hd' hb hc
    hs (R := R) (w := w) rfl hw hR hv hV (e.total i r j hg.rate.large hg.low hj)
    (le_trans (by norm_num : (1:ℝ) ≤ 2) e.scale) (hA N hg.low)
  exact ⟨p,h₁,h₂,m.safe_line W φ i r c hn j t hp hG p hl hb hg basis.spread hk hm hj
    h₀ ((mul_le_mul_of_nonneg_right hd hN).trans h₁) h₂ (hr t) h₃⟩

end Critical.Shield.Method

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup)
open Collar


theorem deep_certificates {D : ℝ} (hd : 100 ≤ D) (hl : 0 ≤ L) (hb : 0 < B) (basis : m.ReadyBasis φ L B) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
    Record.Corridor i.length i →
    ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)) (j : ℕ), j < r.k →
    ∀ (c : ℝ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
    |c-1| ≤ L/i.ε^2 → Principal (matrixKinetic G hG) →
    m.DeepSites W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j D
      ((r.tiles j).region (q.R*N)) (q.A N (r.t (j+1))) q.δ := by
  obtain ⟨e⟩ := constants m (enlarge (m.separation φ L B))
  obtain ⟨T,ht⟩ := eventually_atTop.mp (e.tuning_for (D := D) (by linarith))
  filter_upwards [Collar.grid q m φ hl hb basis.power,Cube.uniform_grid_rank q.setup hl hb 6,
    eventually_ge_atTop (T+1),eventually_ge_atTop (0:ℝ)] with N hg hr hT hN
  intro i hi hu hs hn r j hj c G hG hm hk
  have he : T ≤ (⌊i.length⌋₊:ℝ) := by linarith only [hT,hi,Nat.lt_floor_add_one i.length]
  refine m.deep_cells W φ i r c hn j hG hd hN hl hb (hg i hi hu hs) basis hk hm hj e (ht _ he) ?_
  intro t x y
  let d := base i B c (matrixKinetic G hG) j
  let p := (m.replay r (matrixHeat G hG) j ⌊i.length⌋₊).paint r hn d
  exact hr i hi hn r j hj p d x t y

end Critical.Shield.Method
