import PaperAlignment.FormSquares
import PaperAlignment.FormShortChoice

/-! Compact energy on the selected events with the same short heat probe. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance shortFieldSquaresFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 3200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 150000
variable {p : ℝ} {γ : ℕ → ℝ} {A : ℕ → Set (Space Ω)}

variable {θ : ℝ} {hθ : 0 < θ}

variable [ζ₀ : PrefixWidth] {u : ThermalRange}

def ThermalChoice.square (b : ThermalChoice W φ v H p E) (hθ : 0 < θ) :=
  Rows.CompactEnergy ((v ∘ b.σ) ∘ b.selected.ρ) hθ b.selected.ω

theorem PeelControl.thermal_choose_squares (he : PeelControl W φ q m L B J rates e)
    (hthermal : PeelControl_σ W φ q m L B J rates u) (huz : u.z ≤ 1)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hθ' : θ ≤ 1/16) (hrow : Alarm.Selection.RowControl W φ m L B J rates hθ)
    (hv : Tendsto (length v) atTop atTop)
    (ha : ∀ᶠ n in atTop, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (hs : Tendsto (fun n => (v n).p.i.ε/(v n).radius) atTop (𝓝 0))
    (hp : 0 ≤ p) (hH : p ≤ H) (hc : Clipping W φ H B) (hE : AtCost v p E) :
    ∃ b : ThermalChoice W φ v H p E, b.square hθ := by
  obtain ⟨ρ,hr,hu⟩ := extraction_of_frequently_atTop ha.frequently
  obtain ⟨τ,x,M,ht,hb'⟩ := stabilize (v := v ∘ ρ) (hs.comp hr.tendsto_atTop)
  let σ := ρ ∘ τ
  let w := v ∘ σ
  have hσ := (hr.comp ht).tendsto_atTop
  have hw : Tendsto (length w) atTop atTop := hv.comp hσ
  obtain ⟨t⟩ := hb'.phase
  obtain ⟨b⟩ := he.short_tests hthermal huz hl hb d (hp.trans hH) hc hw (fun n => hu (τ n)) t
    hb'.center hb'.margin_limit hb'.positive hb'.branch
  have hE' : AtCost w p (E ∘ σ) := fun c h => hσ.eventually (hE c h)
  obtain ⟨c,hc₀,hr₀⟩ := hrow
  obtain ⟨a,hsq⟩ := Rows.protect (G := ticket H) d.profiles hw
    (fun n => (w n).allowed) hθ' hc₀ (hr₀ w hw (fun n => hu (τ n)))
    (by rw [ticket_eq]; exact hp.trans hH)
  obtain ⟨f,hf,t,ha'⟩ := b.s.select_with b.d a (fun n => (w n).allowed) b.r d.profiles
    (fun n => (hu (τ n)).2.1) hw hb'.positive hp hH hc hE' b.rows b.costs
  exact ⟨⟨σ,hr.comp ht,x,M,hb',b,f,hf,t⟩,Rows.compact (hsq _ _ t.mono ha')⟩

theorem PeelControl.thermal_choose_conditional_squares (he : PeelControl W φ q m L B J rates e)
    (hthermal : PeelControl_σ W φ q m L B J rates u) (huz : u.z ≤ 1)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hθ' : θ ≤ 1/16) (hrow : Alarm.Selection.RowControl W φ m L B J rates hθ)
    (hv : Tendsto (length v) atTop atTop)
    (ha : ∀ᶠ n in atTop, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (hs : Tendsto (fun n => (v n).p.i.ε/(v n).radius) atTop (𝓝 0))
    (hp : 0 ≤ p) (hH : p < H) (hc : Clipping W φ H B) (hE : AtCost v p E)
    (hk : Tendsto κ atTop (𝓝 0)) (hg : Tendsto γ atTop (𝓝 0))
    (hA : ∀ᶠ n in atTop, Shielded W φ (v n) (A n) (κ n) ∧ E n ⊆ A n ∧
      Real.exp (-γ n*length v n)*(supply P).real (A n) ≤ (supply P).real (E n)) :
    ∃ b : ThermalChoice W φ v H p E, b.profile = 0 ∧ b.square hθ := by
  obtain ⟨ρ,hr,hu⟩ := extraction_of_frequently_atTop ((ha.and hA).and (hE H hH)).frequently
  obtain ⟨τ,x,M,ht,hb'⟩ := stabilize (v := v ∘ ρ) (hs.comp hr.tendsto_atTop)
  let σ := ρ ∘ τ
  let w := v ∘ σ
  have hσ := (hr.comp ht).tendsto_atTop
  have hw : Tendsto (length w) atTop atTop := hv.comp hσ
  obtain ⟨t⟩ := hb'.phase
  have h₀ := hp.trans hH.le
  obtain ⟨b⟩ := he.short_tests hthermal huz hl hb d h₀ hc hw (fun n => (hu (τ n)).1.1) t
    hb'.center hb'.margin_limit hb'.positive hb'.branch
  have hE' : Occupied (supply P) (length w) (γ ∘ σ) H (A ∘ σ) (E ∘ σ) := by
    refine ⟨hw,hg.comp hσ,fun n => (hu (τ n)).2.trans (measureReal_mono (hu (τ n)).1.2.2.1),?_⟩
    intro n
    dsimp only [Function.comp_apply,σ]
    rw [Set.inter_eq_self_of_subset_right (hu (τ n)).1.2.2.1]
    exact (hu (τ n)).1.2.2.2
  obtain ⟨c,hc₀,hr₀⟩ := hrow
  obtain ⟨a,hsq⟩ := Rows.protect (G := ticket H) d.profiles hw
    (fun n => (w n).allowed) hθ' hc₀ (hr₀ w hw (fun n => (hu (τ n)).1.1))
    (by rw [ticket_eq]; exact h₀)
  obtain ⟨t,ha'⟩ := b.s.select_conditional_with b.d a (fun n => (w n).allowed) b.r d.profiles
    (fun n => (hu (τ n)).1.1.2.1) h₀ hc hE'
    (b.outside (A ∘ σ) (κ ∘ σ) (hk.comp hσ) (fun n => (hu (τ n)).1.2.1)) b.costs
  have hM := hb'.positive
  refine ⟨⟨σ,hr.comp ht,x,M,hb',b,0,?_,t⟩,rfl,Rows.compact (hsq _ _ t.mono ha')⟩
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
  unfold Alarm.variance
  positivity

end Critical.Shield.Method
