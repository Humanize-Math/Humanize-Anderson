import Critical.MeterHalfCoverage
import Critical.PivotTests
import Critical.PivotRoom

/-! A limiting site on the extended mesh can use the same solved
direction as the short one. Only the chosen direction is propagated. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotViewFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}



open Trajectory (LocalRay)

def Pivot.ViewProbe (a : Pivot C N) (ρ : State) (w : Input)
    (s : Gauge W φ m B A) (R : ℝ) : Prop :=
  ∀ L ∈ Icc A (2*N), ∀ p : s.Shot (-β*L), s.BeforeShot w (-β*L) (2*R) →
    (∀ h : s.Room w, h.Exclusion (s.grid.firstFace (-β*L)) (Gauge.crudePrice m)) →
      a.Probe ρ w p

theorem Pivot.view_near (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hC : 0 ≤ C) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hj : 0 < J) :
    ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N →
    ∀ {r : Rules}, r.c ≤ 1/16 → 184*(1+C)*64 ≤ r.K →
    ∀ (a : Pivot C N) (ρ : State), a.hit ρ → ∀ {n : ℕ} {w : Input},
      N < (n:ℝ)+1 →
      (NearSite W φ m B J R N n w →
        ∀ s : Gauge W φ m B (max N (n:ℝ)), (∀ᶠ u in 𝓝 w, s.Room u) →
          a.ViewProbe ρ w s R) →
      ∀ᶠ u in 𝓝[stateBox n] w, ∀ {L A : ℝ} (g : Gauge W φ m B A),
        ⌊A⌋₊ = n → N ≤ A → A ≤ -u.1 → Site W φ m B J R N L n u →
          LocalRay (g.view (-β*L)) u (direction (a.move ρ)) (cost r N) := by
  filter_upwards [Pivot.rays W φ m hu hc hC,NearSite.rooms W φ m B J hg hj,
    eventually_gt_atTop (0:ℝ)] with N hn hroom hN
  intro hh r ht hk a ρ hρ n w hl htest
  by_cases hs : NearSite W φ m B J R N n w
  · have he := (hs.floor_eq hN).resolve_right (ne_of_lt hl)
    obtain ⟨s⟩ := hh.grids _ (le_max_left N (n:ℝ))
    have hw := hroom hs s
    have hpos : 0 < cost r N := mul_pos (by linarith only [r.size]) (Real.exp_pos _)
    have hne := s.uniform_ray (L := -2*β*N) (v := direction (a.move ρ)) hw hpos
    filter_upwards [hh.near s he hw,hne.filter_mono nhdsWithin_le_nhds,
      (s.before_center hh hN he rfl hs).filter_mono nhdsWithin_le_nhds] with u hu' h' hb
    intro L A g hi hg hz hsite
    have hab : max N (n:ℝ) ≤ A := max_le hg (hi ▸ Nat.floor_le g.pos.le)
    have hab' := hab.trans (hz.trans hsite.top)
    have hp := s.meter_index hab' (by linarith only [hsite.short,le_max_left N (n:ℝ)])
    have hq := g.meter_index (hz.trans hsite.top) (by linarith only [hsite.short,hg])
    let p : s.Shot (-β*L) := ⟨hp.1,hp.2⟩
    let z : g.Shot (-β*L) := ⟨hq.1,hq.2⟩
    have hy : -2*β*N ≤ -β*L := by linarith only [mul_le_mul_of_nonneg_left hsite.short q.beta.le]
    rw [← s.same_view g (he.trans hi.symm) p z]
    refine h' _ ⟨hy,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le)
      (s.pos.le.trans hab')⟩ p (hn ht hk a ρ hρ s (le_max_left _ _) hs.bottom hw hy p ?_)
    intro h
    have hf := hu' L hsite p
    exact ⟨hf h,htest hs s hw L ⟨hab',hsite.short⟩ p (hb L hsite) hf h⟩
  filter_upwards [not_frequently.mp hs] with u hu'
  intro L A g _ _ _ h
  exact (hu' ⟨L,h⟩).elim

end Critical.Shield.Method.Vary
