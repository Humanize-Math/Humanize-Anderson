import Critical.ClockTreeScan

/-! No partition is required to convert a physical third moment
into the pointwise Fourier estimates at a single time. -/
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




theorem PeelControl.single_tensor (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C ω l u : ℝ} {G : KineticMatrix} {r : b.Retained},
        0 < ω → 1 ≤ C → (∀ i j, G i j = G j i) → matrixCube G (1/32) → matrixCube G (1/8) →
        ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
          TensorTerms r G j t (pairPrice N C ω l u t) (thirdPrice N C ω l u t) →
          TreeTerms r G j t (pairPrice N C ω l u t) (thirdPrice N C ω l u t) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((h.linear_small (scope:=scope) hb d).and
    (balance_clock (scope:=scope) (W:=W) (φ:=φ) (L:=L+1) (B:=B) q.setup.beta))
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  filter_upwards [h.profile_uniform (scope:=scope) hb d,hc,tiny_margins 100000000000000000,
    eventually_ge_atTop X,eventually_ge_atTop (128:ℝ)] with N hp hc hε hX' hN
  intro b hl hv C ω l u G r hω hC hs hG hcube
  have ho := hv.1.origin
  obtain ⟨hsmall,hclock⟩ := hX _ (hX'.trans hl)
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  intro j hj t ht hf
  have hx := Ioo_subset_Icc_self ht
  have hi := r.inputs ho hj hx
  have hpos : 0 < r.profile j t := lt_of_lt_of_le (by have := b.p.i.length_pos; positivity)
    (hp b hl hv r j hj t hx).1
  have hR : TwoLoop.Quadrature.Rule G (radiusTime t) b.p.i.length⁻¹ :=
    ⟨by linarith only [hjac],hG,hs,Mass.pos t,inv_pos.mpr b.p.i.length_pos,
     by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (hN.trans hl),
     ((hclock b rfl ho r).2 j hj t hx).1⟩
  have h₀ := (hsmall b rfl hv r j hj t ht hcube hjac).b
  obtain ⟨h₁,_⟩ := twist_price (l:=l) (u:=u) (t:=t) (by linarith only [hN])
    hl hc hε hω hC h₀
  obtain ⟨h₃,h₄⟩ := hf
  exact ⟨Triple.Quantity.trees hi (real_field ho hj hx) hpos hR hjac h₁ h₃,h₄⟩


end Critical.Shield.Method
