import Critical.ClockTreeAllowance

/-! Elimination of the entire three-point hypothesis in the observed strip. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}

open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}

open WickPrefix

namespace Angular
open Alarm.Mass.Force.Mean PairPath

open Tree






theorem coordinates {G : KineticMatrix} (a : RealAxis.HeatSymbol)
    (ha : a.ω = matrixSymbol G) (hs : ∀ i j, G i j = G j i) (hG : matrixCube G (1/32)) :
    ∃ z : Record.Box, z.matrix = G ∧ a = HeatVectors.a z := by
  let z : Record.Box := ⟨Record.Box.origin.1,Record.Box.origin.2.1,Record.Box.origin.2.2.1,
    fun k => ⟨G k.1.1 k.1.2 - (1:KineticMatrix) k.1.1 k.1.2,
      abs_le.mp ((hG _ _).trans (by norm_num : (1:ℝ)/32 ≤ 1/8))⟩⟩
  have he (i j : Fin 4) (hij : i ≤ j) : z.matrix i j = G i j := by
    change (1:KineticMatrix) i j +
      (G (min i j) (max i j) - (1:KineticMatrix) (min i j) (max i j)) = _
    rw [min_eq_left hij,max_eq_right hij]; ring
  have hz : z.matrix = G := by
    ext i j
    rcases le_total i j with hij | hji
    · exact he _ _ hij
    · exact (z.symm i j).trans ((he _ _ hji).trans (hs _ _))
  refine ⟨z,hz,?_⟩
  have hh (a b : RealAxis.HeatSymbol) (h : a.ω = b.ω) : a = b := by
    cases a; cases b; cases h; rfl
  apply hh
  change a.ω = matrixSymbol z.matrix
  rw [ha,hz]

end Angular

local notation "Θ" => TwoLoop.Physical.Character.allowance

def FourSources {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧ 2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) ∧
  ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < p.u →
    ThirdSize G t (boxError r G j t) (thirdPrice N C p.ω p.l p.u t)

theorem PeelControl.four_sources (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        p.ω ≤ 1 → capAmount rates φ β J ≤ C/2*p.ω → FourSources p → TensorSources p := by
  obtain ⟨C₀,D₀,hC,hD,hmeas⟩ := Angular.measured (scope:=scope) h hb d
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hmeas.and
    ((tiny_margins (10000000000000*Θ*C₀)).and (tiny_margins (10000000000000*Θ*D₀))))
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  filter_upwards [h.profile_uniform (scope:=scope) hb d,hc,eventually_ge_atTop X,
    eventually_ge_atTop (1:ℝ)] with N hp hc hX' hN
  intro b hl hv C D K δ G r p ha hs hG hω hcap hf
  obtain ⟨z,hz,hz'⟩ := Angular.coordinates _ ha hs hG
  obtain ⟨h₀,h₁,h₂⟩ := hX _ (hX'.trans hl)
  have he : r.logRadius 0 ≤ p.l := by
    have hu := mul_nonneg (mul_nonneg zero_le_two p.power.le) (Real.log_nonneg hN)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hu.trans hf.2.1) p.rate)
  have hunit : 1 ≤ C*p.ω := by
    unfold capAmount at hcap
    linarith only [hcap,abs_nonneg (rates.height φ β J)]
  refine ⟨hf.1,hf.2.1,?_⟩
  intro j hj t ht htu
  have hx := Ioo_subset_Icc_self ht
  have hm := h₀ b rfl hv r z hz' j hj t hx
  refine ⟨⟨z,hz,?_⟩,hf.2.2 j hj t ht htu⟩
  intro i l
  exact (hm i l).trans (Angular.fits hN hl hc hC hD h₁ h₂ p.rate hω p.unit hunit
    ((r.before hj).trans hx.1) he (hp b hl hv r j hj t hx).1)

end Critical.Shield.Method

