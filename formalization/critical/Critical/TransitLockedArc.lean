import Critical.TransitLockedFlow
import Critical.AlarmOrigin

noncomputable section
namespace Critical.Shield.Locked
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance transitLockedArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {β : ℝ} {L B N c x : ℝ} {i : Cutoff}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i))
  (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B)
  (start : Start φ (Seed.copy W 0) q.setup L B N i)
  (hp : Principal (matrixKinetic G hG)) (hm : |c-1| ≤ L/i.ε^2)

include fit start hp hm

theorem physical_stage (x : ℝ) (ω : Space Ω) (k : ℕ) (hk : k < r.k) :
    let p := physical W φ m L B N i c x hG hn r
    Nonempty (Stage p.a ((p.pre k).A ω) (r.t (k+1)) (10*q.setup.δ)) := by
  intro p
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  apply stage (p.pre k) ω (r.pos _) (mul_pos (by norm_num) q.setup.pos)
  exact gap W m r hG hn d fit start.good rfl hp (seed_commutes φ (Seed.copy W 0) B i c _)
    ω (start.clipped hm _ _) k hk.le _ (r.step k hk).1 (r.drift k hk).2

theorem physical_earlier (x : ℝ) (ω : Space Ω) (j : ℕ) (hj : j < r.k)
    (u : Fin (r.tiles j).n) (k : ℕ) (hk : k ≤ j) :
    let p := physical W φ m L B N i c x hG hn r
    ∃ e : Earlier ((p.site j u).window ω) (10*q.setup.δ),
      e.s = r.t (k+1) ∧ e.A = (p.pre k).A ω := by
  intro p
  obtain ⟨g⟩ := physical_stage W φ m hG hn r fit start hp hm x ω k (hk.trans_lt hj)
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (rule W m r a ⌊i.length⌋₊).flow r hn d
  let run := f.run d ω hp (start.clipped hm _ _) start.good
    (geometry W m r hG hn d fit rfl (seed_commutes φ (Seed.copy W 0) B i c _) ω)
  exact ⟨⟨r.t (k+1),(p.pre k).A ω,g,run.evolution.increase hk hj.le⟩,rfl,rfl⟩

theorem physical_bound (x : ℝ) (ω : Space Ω) (j : ℕ) (hj : j ≤ r.k) :
    ‖((physical W φ m L B N i c x hG hn r).pre j).V ω‖ ≤ q.setup.potential/micro L B i := by
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (rule W m r a ⌊i.length⌋₊).flow r hn d
  let run := f.run d ω hp (start.clipped hm _ _) start.good
    (geometry W m r hG hn d fit rfl (seed_commutes φ (Seed.copy W 0) B i c _) ω)
  exact amplitude run j hj

omit fit start hp hm in
theorem physical_regular {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
    {L B N c x : ℝ} {i : Cutoff} {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i))
    (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B)
    (start : Start φ (Seed.copy W 0) q.setup L B N i)
    (hp : Principal (matrixKinetic G hG)) (hm : |c-1| ≤ L/i.ε^2)
    (hx : |x| ≤ 2*β/1000) :
    Regular (physical W φ m L B N i c x hG hn r) := by
  refine ⟨?_,fun j hj => margin_interval r j hj start.hl start.hb start.high start.offset hx,?_⟩
  · change 1 < i.length
    linarith only [start.hl,start.hb,start.low,start.bottom]
  · intro k hk t hl hu z
    let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
    exact gap W m r hG hn d fit start.good rfl hp (seed_commutes φ (Seed.copy W 0) B i c _)
      z (start.clipped hm _ _) k hk.le t hl (hu.trans (r.drift k hk).2)


end Critical.Shield.Locked
