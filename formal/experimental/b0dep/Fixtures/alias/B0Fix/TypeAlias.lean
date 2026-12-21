import Surface.Syntax

namespace B0Fix.TypeAlias

def pair (x : Surface.Expr) : Option (Surface.Expr × Surface.Expr) := some (x, x)

abbrev LocalExpr := Surface.Expr
abbrev SExpr := LocalExpr

def triple (x : SExpr) : List SExpr := [x, x, x]

def different (x : SExpr) : List SExpr := [x, x, x, x]

end B0Fix.TypeAlias
