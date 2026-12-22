import Critical.TransitWideRate

/-! A limiting site on the extended mesh can use the same solved
direction as the short one. Only the chosen direction is propagated. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Pivot.WideProbe (a : Pivot C N) (ρ : State) (w : Input)
    (s : Gauge W φ m B A) (R : ℝ) : Prop :=
  ∀ L ∈ Icc A (2*A), ∀ p : s.Shot (-β*L), s.BeforeShot w (-β*L) (2*R) →
    (∀ h : s.Room w, h.Exclusion (s.grid.firstFace (-β*L)) (Gauge.crudePrice m)) →
      a.Probe ρ w p

theorem Pivot.wide_near (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hC : 0 ≤ C) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hj : 0 < J)
    (hcov : ∀ᶠ M in atTop, Gauge.Covered W φ m B J R M) :
    ∀ᶠ N in atTop,
    ∀ {r : Rules}, r.c ≤ 1/16 → 184*(1+C)*64 ≤ r.K →
    ∀ (a : Pivot C N) (ρ : State), a.hit ρ → ∀ {n : ℕ} {w : Input},
      N < (n:ℝ)+1 →
      (NearSite W φ m B J R (max N (n:ℝ)) n w →
        ∀ s : Gauge W φ m B (max N (n:ℝ)), (∀ᶠ u in 𝓝 w, s.Room u) →
          a.WideProbe ρ w s R) →
      ∀ᶠ u in 𝓝[stateBox n] w, ∀ {L A : ℝ} (g : Gauge W φ m B A),
        ⌊A⌋₊ = n → N ≤ A → A ≤ -u.1 → Site W φ m B J R (max N (n:ℝ)) L n u →
          LocalRay (g.view (-β*L)) u (direction (a.move ρ)) (cost r N) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((NearSite.rooms W φ m B J hg hj).and hcov)
  filter_upwards [Pivot.wide_rays W φ m hu hc hC,eventually_ge_atTop T,
    eventually_gt_atTop (0:ℝ)] with N hn hT₀ hN
  intro r ht hk a ρ hρ n w hl htest
  let M := max N (n:ℝ)
  have he₀ : N ≤ M := le_max_left _ _
  have hM := hN.trans_le he₀
  obtain ⟨hroom,hh⟩ := hT M (hT₀.trans he₀)
  by_cases hs : NearSite W φ m B J R M n w
  · have hm : max M (n:ℝ) = M := max_eq_left (le_max_right _ _)
    have hlt : M < (n:ℝ)+1 := max_lt hl (by linarith)
    have he := (hs.floor_eq hM).resolve_right (ne_of_lt hlt)
    rw [hm] at he
    obtain ⟨s⟩ := hh.grids _ le_rfl
    have hw' := hroom hs
    rw [hm] at hw'
    have hw := hw' s
    have hne' := hh.near (n := n) (w := w)
    rw [hm] at hne'
    have hpos : 0 < cost r N := mul_pos (by linarith only [r.size]) (Real.exp_pos _)
    have hne := s.uniform_ray (L := -2*β*M) (v := direction (a.move ρ)) hw hpos
    filter_upwards [hne' s he hw,hne.filter_mono nhdsWithin_le_nhds,
      (s.before_center hh hM he hm.symm hs).filter_mono nhdsWithin_le_nhds] with u hu' h' hb
    intro L A g hi hg hz hsite
    have hab : M ≤ A := max_le hg (hi ▸ Nat.floor_le g.pos.le)
    have hab' := hab.trans (hz.trans hsite.top)
    have hp := s.meter_index hab' hsite.short
    have hq := g.meter_index (hz.trans hsite.top)
      (hsite.short.trans (mul_le_mul_of_nonneg_left hab (by norm_num)))
    let p : s.Shot (-β*L) := ⟨hp.1,hp.2⟩
    let z : g.Shot (-β*L) := ⟨hq.1,hq.2⟩
    have hy : -2*β*M ≤ -β*L := by
      linarith only [mul_le_mul_of_nonneg_left hsite.short q.beta.le]
    rw [← s.same_view g (he.trans hi.symm) p z]
    refine h' _ ⟨hy,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le)
      (s.pos.le.trans hab')⟩ p (hn ht hk a ρ hρ s he₀ (hm.ge.trans hs.bottom) hw hy p ?_)
    intro h
    have hf := hu' L hsite p
    exact ⟨hf h,htest hs s hw L ⟨hab',hsite.short⟩ p (hb L hsite) hf h⟩
  filter_upwards [not_frequently.mp hs] with u hu'
  intro L A g _ _ _ h
  exact (hu' ⟨L,h⟩).elim

end Critical.Shield.Method.Vary
