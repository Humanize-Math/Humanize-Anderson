import PaperAlignment.PowerUniform
import PaperAlignment.PowerQuiet

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance evenFlagsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance evenFlagsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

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




open Reset Method.MeanPath Deep


open scoped ENNReal
local notation "V₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

open Moderate
variable {e : TailRange} {rates : Contact.Rates}

def ModerateEven (eP : ℕ) (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∃ γ₁ : ℝ, 0 < γ₁ ∧
  ∀ o : Optic (Space Ω) β, o.γ ≤ γ₁ →
    ∃ D : ℝ, 0 < D ∧ ∀ {ν₀ : ℝ}, 0 < ν₀ → ν₀ ≤ capEven eP →
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∀ i, a.τ ≤ quarterTime t i → ModerateVisits W₀ φ a o M (stepRadius t i) (Real.sqrt (D*ν₀*Real.log M/M)) j ν₀

open private radius_budget from Critical.SpatialRestartModerateFlags
variable (eP : ℕ)
private theorem union_budget_even (hM : 10 ≤ M) (hξ : ξ ≤ capEven eP) :
    1/M^(eP+11) ≤ M^(-ξ)/2 := by
  have hh : 1 ≤ M := by linarith
  have hp := zero_lt_one.trans_le hh
  have hx : M^(-capEven eP) ≤ M^(-ξ) :=
    Real.rpow_le_rpow_of_exponent_le hh (by linarith)
  refine le_trans ?_ (div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.rpow_neg hp.le,show capEven eP = ((eP+10:ℕ):ℝ) by simp [capEven],Real.rpow_natCast,
    ← one_div,div_div]
  exact one_div_le_one_div_of_le (by positivity) (by
    rw [show M^(eP+11) = M^(eP+10)*M by rw [pow_succ M (eP+10)]]
    exact mul_le_mul_of_nonneg_left (by linarith : 2 ≤ M) (by positivity))

theorem moderate_flags_even (h : PeelControl W₀ φ q m L B J rates e)
    (prof : m.Profiles) (hv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) :
    ModerateEven eP W₀ φ m L B J (rates.height φ β J) := by
  obtain ⟨A,C,c,hA,hC,hc,hmodel⟩ := represented W₀ φ m prof L B
  obtain ⟨δ,hδ,hu⟩ := uniform_cut_even eP h prof hv hl hb he
  refine ⟨min δ (min (c/2) (1/4)),by positivity,?_⟩
  intro o ho
  obtain ⟨hδ',hγ,hγ'⟩ := (show o.γ ≤ δ ∧ o.γ ≤ c/2 ∧ o.γ ≤ 1/4 from
    ⟨ho.trans (min_le_left _ _),ho.trans ((min_le_right _ _).trans (min_le_left _ _)),
      ho.trans ((min_le_right _ _).trans (min_le_right _ _))⟩)
  let κ := min (o.κ/6) (1/4)
  have hk : 0 < κ := by have := o.hk;unfold κ;positivity
  have hkb : κ ≤ o.κ/6 := min_le_left _ _
  have hb' : 0 < o.κ/6 := hk.trans_le hkb
  have hkg : κ+o.γ ≤ 1 := by linarith only [show κ ≤ 1/4 from min_le_right _ _,hγ']
  obtain ⟨K,U,hK,hU,hcut⟩ := hu hk o.hγ.le hδ' hkg
  let D := (4*U*Real.exp κ)^2*K
  have hD : 0 < D := by unfold D;positivity
  refine ⟨D,hD,?_⟩
  intro ξ hξ hξ'
  filter_upwards [hmodel,hcut hξ hξ',quiet_even eP (J:=J) W₀ φ m o hD hξ prof hl hb,
    shielded hK hξ hU hc hγ hC,poly_inv hb' C 1,poly_inv (half_pos hc) C 1,
    margin hD hξ (zero_lt_one.trans_le o.hd),
    eventually_ge_atTop A,eventually_ge_atTop (10:ℝ)] with M hm h₀ hmask hc' h₁ h₂ h₃ ha hM
  have hh : 1 ≤ M := hA.trans ha
  have hM' := zero_lt_one.trans_le hh
  have hm' : 1 < M := by linarith
  rw [neg_mul,pow_one] at h₁ h₂
  have hd : 0 < o.D*bar D ξ M := (by positivity : 0 < 1/M).trans_le h₃
  have hs : 4*U*bar K ξ M*Real.exp κ ≤ o.D*bar D ξ M := by
    rw [←stretch hU hξ hK hm' κ]
    exact le_mul_of_one_le_left (bar_pos hD hξ hm').le o.hd
  have hboost : 0 < 4*U*bar K ξ M := mul_pos (by positivity) (bar_pos hK hξ hm')
  have hw' := radius_budget hM
  intro a j t hma h₀' hf hs' hu₀ i hi
  have hw := step_pos t i
  have hlen := (scales h₀').1.trans hma
  obtain ⟨l,hl',hlw,hpad,Y,hY,hf',he'⟩ := hm hlen h₀' hf hi
  have ham : A ≤ M^8 := ha.trans (le_self_pow₀ hh (by decide))
  refine ⟨⟨l,hl',hpad.trans (mul_le_mul_of_nonneg_right ham hw.le)⟩,?_⟩
  intro x
  obtain ⟨U₀,hU₀,hpU,hsU⟩ := hmask hma h₀' hf.bound hs' hi x
  have hpU' := hpU.trans (union_budget_even eP hM hξ')
  by_cases hx : ∃ y, Frozen a (lastAt a.r j (stepRadius t i^2)) (stepRadius t i) y
  · have hR : A ≤ M^3 := ha.trans (le_self_pow₀ hh (by decide))
    obtain ⟨E,hreads,hgets,hgives⟩ := amplify_cut hk.le o.hγ.le hC.le hA (by positivity : 0 < M^2)
      hw hboost hR hc' hY hf' hl' hlw hpad x W₀ (a := a)
    have hE := hreads.mono (mul_le_mul_of_nonneg_right hw' hw.le)
    refine ⟨U₀ ∪ E,(hU₀.both hE).1,?_,?_⟩
    · obtain ⟨y,hy⟩ := hx
      obtain ⟨V,hV,hv'⟩ := h₀ hma h₀' hf hs' hu₀ hi y hy x
      have hy' : (supply P).real E ≤ M^(-ξ)/2 := by
        refine (measureReal_mono ?_).trans hV
        intro z hz
        by_contra hn
        have hbad := hgives z hz
        rw [←he' y hy z,show 4*U*bar K ξ M/4 = U*bar K ξ M by ring] at hbad
        exact no_peak _ _ _ _ _ _ (Y:=y.rawKernel (le_refl (1/4:ℝ)) z) (hv' z hn) hbad
      exact (measureReal_union_le _ _).trans ((add_le_add hpU' hy').trans (by linarith))
    intro z hz u hu'
    refine ⟨hsU z (fun h => hz (.inl h)) u hu',?_⟩
    intro y hy p v
    rw [he' y hy z]
    exact le_of_not_gt fun hbad => hz (.inr (hgets z
      (close_region hk hkb hC hc hb' o.hγ hγ hd hM' (by linarith : 3 ≤ M) le_rfl
        (h₁.trans h₃) (h₂.trans h₃) hs hw (hY.size _) x u hu' p v hbad)))
  exact ⟨U₀,hU₀,hpU'.trans (by have := Real.rpow_pos_of_pos hM' (-ξ); linarith),
    fun z hz u hu' => ⟨hsU z hz u hu',fun y hy => (hx ⟨y,hy⟩).elim⟩⟩

end Critical.Shield.Spatial.Quartic


