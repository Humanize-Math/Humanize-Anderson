import Critical.MeterMatch
import Critical.MeterRays

/-! The selected first variation is only evaluated at the base point.
Only one reference schedule per strip and one boundary map per point
are used, with all observation times permitted by nearby sites. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
open Trajectory (Rules velocities direction)
open Trajectory.Chart (moveCost)
open Lifts (MatrixData)
variable {C b : ℝ} {r : Rules}

open Trajectory (activeStrip stateBox LocalRay)

theorem Pivot.rays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hu : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {r : Rules}, r.c ≤ 1/16 → 184*(1+C)*64 ≤ r.K →
    ∀ (a : Pivot C N) (ρ : State), a.hit ρ →
    ∀ {A : ℝ} (s : Gauge W φ m B A), N ≤ A → ∀ {w : Input}, A ≤ -w.1 →
    (∀ᶠ u in 𝓝 w, s.Room u) → ∀ {y : ℝ}, -2*β*N ≤ y → ∀ p : s.Shot y, a.Transfers ρ w p →
      LocalRay (s.view y) w (direction (a.move ρ)) (cost r N/4) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Gauge.account W φ m B)
  obtain ⟨V,hV⟩ := eventually_atTop.mp (Gauge.Shot.checked W φ m hc)
  obtain ⟨T,ht⟩ := hc
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,eventually_ge_atTop V,
    eventually_ge_atTop |q.setup.loss.K|,eventually_ge_atTop (32*(4*(1+C))*(1+8/β)^2),
    eventually_ge_atTop C] with N hT hU' hV' hk hN hC'
  intro r hr hr' a ρ he A s ha w hw h₀ y hy p hp
  let r' : Rules := {r with K := r.K/4, size := by linarith only [hC,hr']}
  have ht' := a.terminal ρ he hC' ha h₀ hp
  have hh : p.Checked w (direction (a.move ρ)) (cost r' N) := by
    refine ht'.checked h₀ hu (by positivity) hr hN ha hy (hk.trans ha) ?_
    intro h
    have hl : h.data.i.length = -w.1 := record_length h.pos w.2.1
    have hb := ht h.data.i (hT.trans (ha.trans (hw.trans hl.ge))) h.data.size.strength
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    rw [show Gauge.crudePrice m+2+1 = Gauge.crudePrice m+3 by ring]
    exact mul_le_mul_of_nonpos_left (hw.trans hl.ge)
      (by linarith only [Gauge.crudePrice_ge m,abs_nonneg m.badRate])
  have hm := hV A (hV'.trans ha) p h₀.self_of_nhds hw hh
  rw [show cost r N / 4 = cost r' N by unfold cost; dsimp only [r']; ring]
  exact p.local_ray h₀ (hm.balanced (hU A (hU'.trans ha) s) h₀)

def Focused (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C : ℝ) (r : Rules) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n,
    (∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
      d ∈ (r.tests N n).good u ∧ (N < (n:ℝ)+1 → ∀ L, ¬Site W φ m B J R N L n u)) ∨
    (∃ (s : Gauge W φ m B (max N (n:ℝ))) (a : Pivot C N),
      ⌊max N (n:ℝ)⌋₊ = n ∧ max N (n:ℝ) ≤ -w.1 ∧ (∀ᶠ z in 𝓝 w, s.Room z) ∧
      ∀ ρ : State, a.hit ρ → ∀ᶠ u in 𝓝[stateBox n] w,
        a.move ρ ∈ (r.tests N n).good u ∧
        ∀ L, Site W φ m B J R N L n u → ∀ p : s.Shot (-β*L), a.Transfers ρ w p)

theorem focused_local (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ r : Rules, r.δ ≤ 1/400 → 184*(1+C)*64 ≤ r.K → r.c ≤ 1/16 →
      Focused W φ m B J R N C r →
      (observe W φ m B J R r).Local N ∧ ObservesMean W φ m B J R N (observe W φ m B J R r) := by
  filter_upwards [Pivot.rays W φ m hu hc hC,meter_regular W φ m B J R] with N hn hl
  intro r hr hk ht h
  refine ⟨observe_local.mpr ?_,fun _ => Set.Subset.rfl,fun n => ⟨r.tests N n,rfl⟩,hl⟩
  intro n h₁ w h₂
  rcases h n h₁ w h₂ with ⟨d,hd,h₃⟩|⟨s,a,he,ha,hw,hh⟩
  · refine ⟨d,hd,h₃.mono fun _ h' => ⟨h'.1,?_⟩⟩
    intro L A g hi hg _ hs
    have hu := Nat.lt_floor_add_one A
    rw [hi] at hu
    exact (h'.2 (hg.trans_lt hu) L hs).elim
  obtain ⟨ρ,hρ,_⟩ := a.solve
  have hpos : 0 < cost r N := mul_pos (by linarith only [r.size]) (Real.exp_pos _)
  have he' := s.uniform_ray (L := -2*β*N) (v := direction (a.move ρ)) hw hpos
  refine ⟨a.move ρ,a.admissible ρ hρ hr hk,?_⟩
  filter_upwards [hh ρ hρ,he'.filter_mono nhdsWithin_le_nhds] with u hu' h'
  refine ⟨hu'.1,?_⟩
  intro L A g hi hg hz hs
  have hab : max N (n:ℝ) ≤ A := max_le hg (hi ▸ Nat.floor_le g.pos.le)
  have hab' := hab.trans (hz.trans hs.top)
  have hp := s.meter_index hab' (by linarith only [hs.short,le_max_left N (n:ℝ)])
  have hq := g.meter_index (hz.trans hs.top) (by linarith only [hs.short,hg])
  let p : s.Shot (-β*L) := ⟨hp.1,hp.2⟩
  let z : g.Shot (-β*L) := ⟨hq.1,hq.2⟩
  have hy : -2*β*N ≤ -β*L := by linarith only [mul_le_mul_of_nonneg_left hs.short q.beta.le]
  rw [← s.same_view g (he.trans hi.symm) p z]
  exact h' _ ⟨hy,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le)
    (s.pos.le.trans hab')⟩ p (hn ht hk a ρ hρ s (le_max_left _ _) ha hw hy p (hu'.2 L hs p))

end Critical.Shield.Method.Vary
