import PaperAlignment.CommonSegmentConnected

/-! A common measurable function of two identically distributed tapes.
Products below use the joint law of their inputs, including the mark. -/
noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open ProbabilityTheory Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace NNReal
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "I" => Grid 4
variable {X Y S : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {f : X → S} {g : Y → S}
  {μ : Measure X} {ν : Measure Y}
  {N M D W ξ t r : ℝ} {a m : Coordinates.Kinetic}


def SharedReadout (f : X → S) (g : Y → S) (u : X → ℝ) (v : Y → ℝ) : Prop :=
  ∃ H : S → ℝ, Measurable H ∧ (∀ x, H (f x) = u x) ∧ (∀ y, H (g y) = v y)

namespace SharedReadout
variable {u p : X → ℝ} {v q : Y → ℝ}

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem mul (h : SharedReadout f g u v) (k : SharedReadout f g p q) :
    SharedReadout f g (fun x => u x*p x) (fun y => v y*q y) := by
  obtain ⟨U,hU,hu,hv⟩ := h
  obtain ⟨V,hV,hp,hq⟩ := k
  exact ⟨_,hU.mul hV,fun x => congrArg₂ (· * ·) (hu x) (hp x),
    fun y => congrArg₂ (· * ·) (hv y) (hq y)⟩

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem scale_sub (h : SharedReadout f g u v) (k : SharedReadout f g p q) (c : ℝ) :
    SharedReadout f g (fun x => c*u x-p x) (fun y => c*v y-q y) := by
  obtain ⟨U,hU,hu,hv⟩ := h
  obtain ⟨V,hV,hp,hq⟩ := k
  exact ⟨fun z => c*U z-V z,(measurable_const.mul hU).sub hV,
    fun x => by simp only [hu,hp], fun y => by simp only [hv,hq]⟩

theorem law (h : SharedReadout f g u v) (e : IdentDistrib f g μ ν) : IdentDistrib u v μ ν := by
  obtain ⟨U,hU,hu,hv⟩ := h
  exact (show u = U ∘ f from (funext hu).symm).symm ▸
    (show v = U ∘ g from (funext hv).symm).symm ▸ e.comp hU

theorem covariance (h : SharedReadout f g u v) (k : SharedReadout f g p q)
    (e : IdentDistrib f g μ ν) : cov μ u p = cov ν v q := by
  rw [cov,cov,((h.mul k).law e).integral_eq,(h.law e).integral_eq,(k.law e).integral_eq]

variable {U : I → X → ℝ} {V : I → Y → ℝ}

theorem means (e : IdentDistrib f g μ ν) (h : ∀ k, SharedReadout f g (U k) (V k)) :
    mean μ U = mean ν V := funext fun k => ((h k).law e).integral_eq

theorem reading (e : IdentDistrib f g μ ν) (h : ∀ k, SharedReadout f g (U k) (V k)) :
    raw μ N a U = raw ν N a V := by
  rw [raw,raw,means e h,((h 0).law e).variance_eq]

end SharedReadout

theorem shared_connected
    {V T Q U : ℝ → I → X → ℝ} {V' T' Q' U' : ℝ → I → Y → ℝ}
    {K : ℝ → I → ℝ} (e : IdentDistrib f g μ ν)
    (hv : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, SharedReadout f g (V s k) (V' s k))
    (ht : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, SharedReadout f g (T s k) (T' s k))
    (hq : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, SharedReadout f g (Q s k) (Q' s k))
    (hu : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, SharedReadout f g (U s k) (U' s k))
    (h : SegmentConnected μ D N W ξ a m K V T Q U) :
    SegmentConnected ν D N W ξ a m K V' T' Q' U' := by
  have h₀ : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  constructor
  · rw [← SharedReadout.reading e (hv _ h₁)]
    exact h.fixed
  · rw [← SharedReadout.reading e (hv _ h₀)]
    exact h.near
  · intro s hs
    have hh := Ioo_subset_Icc_self hs
    rw [← (hq _ hh 0).covariance (hv _ hh _) e]
    exact h.covariance s hs
  · intro s hs
    have hh := Ioo_subset_Icc_self hs
    have hmean : mean μ (remainder (a-m) K V Q s) = mean ν (remainder (a-m) K V' Q' s) :=
      SharedReadout.means e fun k => (hv _ hh k).scale_sub (hq _ hh k) _
    rw [← hmean]
    exact h.kinetic _ hs
  · rw [← (hv _ h₀ 0).covariance (ht _ h₀ _) e]
    exact h.projected
  · rw [← SharedReadout.means e (ht _ h₀)]
    exact h.initial
  · intro s hs
    have hh := Ioo_subset_Icc_self hs
    rw [← (hu _ hh 0).covariance (hv _ hh _) e,← (hq _ hh 0).covariance (ht _ hh _) e]
    exact h.mixed _ hs
  intro s hs
  have hh := Ioo_subset_Icc_self hs
  have hmean : mean μ (remainder (a-m) K T U s) = mean ν (remainder (a-m) K T' U' s) :=
    SharedReadout.means e fun k => (ht _ hh k).scale_sub (hu _ hh k) _
  rw [← hmean]
  exact h.difference _ hs

end Critical.LinearFlow.Meter
