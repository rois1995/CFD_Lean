import CFDLean.Exec.FV.Kernel
import CFDLean.Exec.MusclKernel

namespace CFDLean.Exec.FV.Instances.BurgersHLL

variable {α A : Type} [Scalar α]

/-- Davis speeds for the oriented Burgers normal, clipped to include zero. -/
def signals (normal left right : α) : α × α :=
  let vL := normal * left
  let vR := normal * right
  (Scalar.min 0 (Scalar.min vL vR), Scalar.max 0 (Scalar.max vL vR))

def signalRate (speeds : α × α) : α :=
  Scalar.max (-speeds.1) speeds.2

def rate (projection : A → α) (area : A) (left right : α) : α :=
  signalRate (signals (projection area) left right)

def line (area : α) : α := area

def diagonal (area : α × α) : α := area.1 + area.2

variable [LT α] [DecidableLT α]

/-- Evaluate the HLL formula for supplied signals. Coincident speeds require no division. -/
def fromSignals (normal left right : α) (speeds : α × α) : α :=
  let (sL, sR) := speeds
  if sL < sR then
    let fL := normal * Scalar.burgersFlux left
    let fR := normal * Scalar.burgersFlux right
    (sR * fL - sL * fR + sL * sR * (right - left)) / (sR - sL)
  else 0

def transfer (projection : A → α) : NumericalTransfer A α :=
  fun area left right =>
    let normal := projection area
    fromSignals normal left right (signals normal left right)

end CFDLean.Exec.FV.Instances.BurgersHLL
