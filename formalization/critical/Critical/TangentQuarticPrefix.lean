import Critical.TangentQuarticMaskBounds
import Critical.SpatialKernelPrices
import Critical.JointPeelControl
import Critical.MeanCap
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticPrefixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticPrefixProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Method.MeanPath Alarm.OffBall.Source Alarm.Mass
variable {e : TailRange} {rates : Contact.Rates}

theorem age_arc (hf : Face a t j) (hi : a.τ ≤ quarterTime t i) :
    let s := stepRadius t i
    Real.log s ∈ a.r.arc (lastAt a.r j (s^2)) ∧ Real.log s ≤ t := by
  intro s
  have hs : 0 < s := step_pos _ _
  have hx : s ≤ Real.exp t :=
    (sq_le_sq₀ hs.le (Real.exp_pos t).le).mp (step_top t i)
  have hc := (Real.log_le_iff_le_exp hs).mpr hx
  let k := lastAt a.r j (s^2)
  have hk : k ≤ j := last_le _ _ _
  refine ⟨⟨?_,?_⟩,hc⟩
  · rw [Mesh.logPoint,min_eq_left (hk.trans hf.bound)]
    exact Real.log_le_log (Real.sqrt_pos.mpr (a.r.pos _))
      (Real.sqrt_le_iff.mpr ⟨hs.le,at_last _ (by
        unfold s
        rw [step_sq]
        exact hi.trans (le_mul_of_one_le_left (quarter_pos _ _).le (by norm_num)))⟩)
  · change Real.log s ≤ a.r.logPoint (k+1)
    rcases hk.eq_or_lt with hh|hh
    · rw [hh]; exact hc.trans hf.inside.2
    rw [Mesh.logPoint,min_eq_left (hh.trans_le hf.bound)]
    exact Real.log_le_log hs (Real.le_sqrt_of_sq_le (last_lt (Nat.lt_succ_self k) hh).le)

theorem prior_amplitude (ha : AdmissibleRecord W₀ φ q m L B J a) (hj : j ≤ a.r.k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖(a.pre j).V z‖ ≤ C := by
  obtain ⟨N,p,r,h,ht,hp,_,_,_,_,rfl⟩ := ha
  have hh : 0 < micro (L+1) B p.i := (r.pos 0).trans_eq r.start
  exact ⟨_,div_nonneg q.setup.bound hh.le,
    fun z => Alarm.physical_bound W₀ φ m (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r ht h hp (point_mass p.size.length p.mass) _ z j hj⟩

theorem thaw {f z c K : ℝ} (hs : 0 < s)
    (hp : NearPoints a P j (Real.log s) f z K c) {y : Contact (Space Ω) β}
    (hy : Frozen a j s y) :
    SmallPoints (supply P) y.field y.eighth s a.i.length
      (roughThreshold f a.i.length 4) z K c := by
  have hr : -y.s = Real.log s := by
    refine Real.exp_injective ?_
    rw [Real.exp_log hs]
    exact (sq_eq_sq₀ (Real.exp_pos _).le hs.le).mp hy.time
  have he : courseField a j (-y.s) = y.field := by
    funext z
    rw [courseField,←hy.symbol,←hy.phase,y.arc_field]
  rw [←hr] at hp
  have hv : Real.exp (-y.s) = s := by rw [hr,Real.exp_log hs]
  rw [NearPoints,he,hv] at hp
  exact hp

theorem prefix_points (h : PeelControl W₀ φ q m L B J rates e) :
    ∃ e' : TailRange, ∀ K > 0, ∀ᶠ M : ℝ in atTop,
    ∀ {a : Course (Space Ω) m} {t : ℝ} {j i : ℕ},
      a.i.length = M → AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      priorSafe a P j → nearCap a P (rates.height φ β J*a.i.variance)
        (coupling a.i.strength a.i.ε) j t → a.τ ≤ quarterTime t i →
      ∀ y, Frozen a (lastAt a.r j (stepRadius t i^2)) (stepRadius t i) y →
      SmallPoints (supply P) y.field y.eighth (stepRadius t i) M
        (roughThreshold e'.f M 4) e'.z K e'.c := by
  obtain ⟨e',h'⟩ := h.prefix
  refine ⟨e',fun K hK => ?_⟩
  filter_upwards [h' K hK] with M hm
  intro a t j i hM ha hf hp hn hi y hy
  subst M
  obtain ⟨hx,hr⟩ := age_arc hf hi
  have hk := last_le a.r j (stepRadius t i^2)
  have hc := MeanPath.earlier hn hk hx hr
  exact thaw (step_pos _ _) (hm a rfl ha _ (hk.trans hf.bound) _ hx hc
    (fun l hl => hp l (hl.trans_le hk))).2 hy


end Critical.Shield.Spatial.Quartic
