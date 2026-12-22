import Critical.ClockWickPaidTests

/-! Gronwall bound for the projected covariance along all observed prefixes. -/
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




namespace WickPrefix
open MeanPath


theorem projected_pair (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        Mean.pairCost μ₀ (r.field j t) t ≤
          C/N*(tiny N^505 + Real.exp (-(t-r.logRadius 0))) := by
  let A := rates.height φ β J
  let M := capConstant A
  have hM : 0 ≤ M := (cap_pos A).le
  have he : (truncated e).z ≤ 1 := min_le_right _ _
  obtain ⟨K,D,hK,hD,hp⟩ := MeanPath.covariance W φ m L J A
    d.profiles d.moving hb he
  obtain ⟨U,C,hU,hC,hu⟩ := MeanPath.smooth W φ m L B J d.profiles d.moving he
  let H := MeanPath.factor C D M q.setup.loss.K
  have hH : 0 ≤ H := (MeanPath.factor_pos hC hD hM q.setup.loss.pos.le).le
  refine ⟨D*(1+H),by positivity,?_⟩
  unfold During at hp
  filter_upwards [hp,hu,upto (scope:=scope) h hK,upto (scope:=scope) h hU,
    eventually_ge_atTop (1:ℝ),tiny_margins (2*C)] with N hp hu h₁ h₂ hN hm
  intro b ha hv r j hj t ht
  subst N
  have hs {i} (hi : i ≤ b.j) : priorSafe b.p P i := fun l hl => hv.2.1 l (hl.trans_le hi)
  have hc (i) (hi : i ≤ b.j) (y) (hy : y ∈ b.p.r.arc i) :
      value b.p P i y ≤ H*tiny b.p.i.length^505 := by
    have hk := hi.trans_lt b.inside
    have hh : MeanPath.Bounds b.p P i y C D M := by
      constructor
      · intro l s h
        have h₀ := h.1.trans hi
        exact hu b.p rfl hv.1 l (h₀.trans_lt b.inside) s h.2.1 (hs h₀)
          (h₂ b rfl hv l h₀ s h.2.1)
      · intro l s h
        have h₀ := h.1.trans hi
        have ha := facts hv.1 d.moving (h₀.trans_lt b.inside) (hs h₀) h.2.1
        exact ⟨(abs_nonneg _).trans ha.1.ge,cap_bound hv.1 d.moving
          (h₀.trans_lt b.inside) (hs h₀) h.2.1 (near hv h₀ h.2.1)⟩
      · intro l s h
        have h₀ := h.1.trans hi
        exact hp b.p rfl hv.1 l (h₀.trans_lt b.inside) s h.2.1 (near hv h₀ h.2.1)
          (hs h₀) (h₁ b rfl hv l h₀ s h.2.1)
    exact gronwall hh hy hN hC hD hM q.setup.loss.pos.le (lifespan hv.1 hk (hs hi) hy) hm
  have hk := hj.trans r.prior
  have hy := scan_arc hk (retained_arc r hj ht)
  have hn := b.p.i.length_pos
  have hz := tiny_pos hn
  have hh := hp b.p rfl hv.1 j (hk.trans_lt b.inside) t hy (near hv hk hy)
    (hs hk) (h₁ b rfl hv j hk t hy) (H*tiny b.p.i.length^505)
    (by positivity) (fun i hi y hy _ => hc i (hi.trans hk) y hy)
  have he : b.p.r.logPoint 0 = r.logRadius 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),Visit.Retained.logRadius,if_pos (Nat.zero_le _)]
  rw [MeanPath.weight,retained_field hv.1.origin r hj ht,he,power_scale hn] at hh
  refine hh.trans ?_
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ D*H*b.p.i.length⁻¹*Real.exp (-(t-r.logRadius 0)) by positivity]

end WickPrefix
end Critical.Shield.Method
